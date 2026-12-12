#!/usr/bin/env python3
"""Certify upper/lower common support over an unfactored lower norm."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from itertools import permutations
from random import Random
from math import lcm, gcd, isqrt, prod
from multiprocessing import get_context
from pathlib import Path
from resource import getrusage, RUSAGE_SELF
from runpy import run_path
from time import monotonic

from flint import fmpq_poly as Q, fmpz_poly as Z, fmpq, fmpz, nmod_poly
from sympy import isprime, primitive_root, sieve

HELPER_SHA = 'ba45012c924f545d73b158d2d0d96b1ae94119ac85bb219670e42c5ddc781702'
NORM_DIGITS = {5:138,7:427,29:34055,41:97522,59:290151}
t0=monotonic()
def msg(*x):
    print(round(monotonic()-t0,3),*x,flush=True)


def strip(n,m):
    g=n.gcd(m)
    while g>1:
        n//=g
        g=n.gcd(g)
    return n


def rows(q, A):
    return [[A[i+q*j] + (A[q*q] if i==j==0 else 0)
             for j in range(q)] for i in range(q)]


def harmonic(q):
    n=q*q
    L=fmpz(lcm(*range(1,n+1)))
    return L,Z([L]+[L//j for j in range(1,n+1)])


def prepare(q,A,excluded):
    R=rows(q,A)
    f=Z([1]*q)
    lo=Z([sum(r) for r in R])%f
    return R,f,lo,*prepare_from_lo(q,f,lo,excluded)


def prepare_from_lo(q,f,lo,excluded):
    W=lo.resultant(f)
    assert W>0
    D=strip(W,excluded)
    g,u,_=Q(lo).xgcd(Q(f))
    assert g==Q([1])
    U=u*W
    assert U.denom()==1
    ZU=U.numer()
    assert (ZU*lo)%f==Z([W])
    trace=lambda P:q*P[0]-sum(P.coeffs())
    J=trace(ZU)
    Jx=trace((ZU*Z([0,1]))%f)
    M=strip(D,J)
    bad=D//M
    assert M.gcd(bad)==1 and M.gcd(J)==1
    if M>1:
        r=(Jx*pow(J,-1,M))%M
        assert pow(r,q,M)==1 and (r-1).gcd(M)==1
        assert sum(c*pow(r,i,M) for i,c in enumerate(lo.coeffs()))%M==0
    else:
        r=None
    return W,M,bad,r


def gcd_leaves(F,G,stats):
    """Return monic gcd witnesses for every prime in the input modulus."""
    ring=F.r
    code,H,U,V=ring.xgcd(F,G)
    if code==0 and len(H) and H[len(H)-1]==1:
        assert U*F+V*G==H
        assert len(F%H)==len(G%H)==0
        stats['fast-leaves']+=1
        return [(ring.M,H)]
    A,B=F,G
    while len(B):
        z=B[len(B)-1]
        g=gcd(z,ring.M)
        if g!=1:
            assert 1<g<ring.M
            stats['split-nonunits']+=1
            a,b=F.coefficients(),G.coefficients()
            output=[]
            for m in (g,ring.M//g):
                child=BZ['Ring'](m)
                output.extend(gcd_leaves(child.poly(a),child.poly(b),stats))
            return output
        B=B*pow(z,-1,ring.M)
        A,B=B,A%B
    stats['guarded-leaves']+=1
    return [(ring.M,A*A.r.poly([pow(A[len(A)-1],-1,ring.M)]))]


def inner_norm(q, C, a, b):
    """Newton trace norm in R=Z/M[Y]/(C) and then R[T]/(T^q-a)."""
    ring=C.r
    zero,one=ring.poly(),ring.poly([1])
    inv=[0]+[pow(i,-1,ring.M) for i in range(1,q+1)]
    def times(F,G):
        h=[zero for _ in range(q)]
        for j,x in enumerate(F):
            for k,y in enumerate(G):
                d=j+k
                z=(x*y)%C
                if d>=q:
                    z=(z*a)%C
                h[d%q]=(h[d%q]+z)%C
        return h
    powers=[zero]
    P=b
    for ell in range(1,q+1):
        powers.append((P[0]*q)%C)
        if ell<q:
            P=times(P,b)
    es=[one]
    for k in range(1,q+1):
        c=zero
        for ell in range(1,k+1):
            term=es[k-ell]*powers[ell]
            c=c+term if ell%2 else c-term
        es.append((c*inv[k])%C)
    return es[-1]


def higher_ranks(q,R,f,lo,modulus):
    """The entire rank>1 sector, without choosing one lower root."""
    ring=BZ['Ring'](int(modulus))
    first=gcd_leaves(ring.poly(f.coeffs()),ring.poly(lo.coeffs()),Counter())
    records=[]
    for M,C in first:
        assert len(C)>2
        r=C.r
        Y=r.poly([0,1])
        pw=[r.poly([1])]
        for i in range(1,q):
            pw.append((pw[-1]*Y)%C)
        assert (pw[-1]*Y)%C==pw[0]
        for j in range(1,q):
            b=[]
            for j0 in range(q):
                if R is not None:
                    value=r.poly()
                    for i,co in enumerate(R[j0]):
                        value=(value+pw[i*j%q]*int(co%M))%C
                elif j0==0:
                    value=r.poly([1])
                    for i in range(1,q+1):
                        value=(value+pw[i*j%q]*pow(q*i,-1,M))%C
                else:
                    value=r.poly()
                    for i in range(q):
                        value=(value+pw[i*j%q]*pow(j0+q*i,-1,M))%C
                b.append(value)
            norm=inner_norm(q,C,pw[j],b)
            for m,H in gcd_leaves(C,norm,Counter()):
                records.append((j,m,len(H)-1))
    return records


class CauchyRows:
    """Fast shifted-Cauchy evaluation at 1,...,q-1 over a composite ring."""
    def __init__(self,ring,q):
        self.ring=ring
        self.q=q
        self.M=fmpz(ring.M)
        self.domain=self.product_tree([ring.poly([-i,1]) for i in range(1,q)])
        self.poles=self.product_tree([ring.poly([q*i,1]) for i in range(q)])
        ds=self.evaluate(self.poles[0],self.domain)
        self.inv_d=self.batch_inverse(ds)
        self.inv_qj=self.batch_inverse([q*j for j in range(1,q+1)])

    def product_tree(self,polys):
        if len(polys)==1:
            return (polys[0],)
        k=len(polys)//2
        u,v=self.product_tree(polys[:k]),self.product_tree(polys[k:])
        return (u[0]*v[0],u,v)

    def evaluate(self,f,tree):
        rem=f%tree[0]
        if len(tree)==1:
            return [fmpz(rem[0]) if len(rem) else fmpz(0)]
        return self.evaluate(rem,tree[1])+self.evaluate(rem,tree[2])

    def batch_inverse(self,values):
        prefix=[fmpz(1)]
        for x in values:
            prefix.append(prefix[-1]*x%self.M)
        u=pow(prefix[-1],-1,self.M)
        ret=[]
        for i in reversed(range(len(values))):
            ret.append(u*prefix[i]%self.M)
            u=u*values[i]%self.M
        assert u==1
        return ret[::-1]

    def numerator(self,weights,tree,lo,hi):
        if hi-lo==1:
            return self.ring.poly([weights[lo]])
        k=lo+(hi-lo)//2
        _,u,v=tree
        return (self.numerator(weights,u,lo,k)*v[0]
                +u[0]*self.numerator(weights,v,k,hi))

    def all(self,weights):
        N=self.numerator(weights,self.poles,0,self.q)
        vals=self.evaluate(N,self.domain)
        # The q² harmonic term reduces to the constant weight.
        b0=(1+sum(weights[j%self.q]*self.inv_qj[j-1]
                  for j in range(1,self.q+1)))%self.M
        return [b0]+[v*u%self.M for v,u in zip(vals,self.inv_d)]


def orientation(j):
    q,R,M,pw,Ring,paired,L,cauchy=ANCHOR
    ring=Ring(int(M))
    Y=[pw[i*j%q] for i in range(q)]
    if cauchy:
        fast=CauchyRows(ring,q)
        b=fast.all(Y)
        if j==1 and R is not None:
            assert [(x*L)%M for x in b]==[sum(c*y for c,y in zip(row,Y))%M for row in R]
    else:
        b=[sum(c*y for c,y in zip(row,Y))%M for row in R]
    ff,gg=ring.poly([-pw[j]]+[0]*(q-1)+[1]),ring.poly(b)
    if paired:
        inv_Y=[pw[-i*j%q] for i in range(q)]
        inv_b=(fast.all(inv_Y) if cauchy else
               [sum(c*y for c,y in zip(row,inv_Y))%M for row in R])
        if cauchy and j==1 and R is not None:
            assert [(x*L)%M for x in inv_b]==[sum(c*y for c,y in zip(row,inv_Y))%M for row in R]
        inverse=ring.poly([inv_b[0]] + [inv_b[q-k]*pw[-j]%M for k in range(1,q)])
        gg=(gg*inverse)%ff
    stats=Counter()
    ls=gcd_leaves(ff,gg,stats)
    hits=[(m,len(H)-1) for m,H in ls if len(H)>1]
    return j,hits,stats,getrusage(RUSAGE_SELF).ru_maxrss


def direct_low(q,n,L,W):
    """Strip only small prime supports actually present in the lower norm."""
    g=L.gcd(W)
    rows=[]
    for p in sieve.primerange(2,n+1):
        if g==1:
            break
        if g%p!=0:
            continue
        while g%p==0:
            g//=p
        if p==q:
            raise AssertionError('degree prime divides lower norm despite monomial reduction')
        P=1
        while P*p<=n:
            P*=p
        b=n//P
        X=nmod_poly([0,1],p)
        H=nmod_poly([0]+[pow(i,-1,p) for i in range(1,b+1)],p)
        lower=H.gcd(X.pow_mod(q,H)-1)
        upper=H.gcd(X.pow_mod(n,H)-1)
        if not lower(1):
            lower//=X-1
            upper//=X-1
        assert lower.degree()>0
        rows.append((p,lower.degree(),upper.degree()-lower.degree()))
    assert g==1
    return rows


def negative_high_control(q,A,f,lo,W,list_hits):
    """Independent exact upper scalar norm for tiny q, not the main method."""
    U=Z([int(j%q==0) for j in range(q*q-q+1)])
    V=U.resultant(A)
    d=int(W.gcd(V))
    assert all(d%p==0 for p in list_hits)
    if not list_hits:
        assert d==1
    else:
        assert strip(fmpz(d),fmpz(list_hits[0]))==1
    return d


def independent_cauchy_controls():
    rng=Random(121607)
    k=0
    for q,p,r in ((3,11,13),(5,31,101),(11,127,131)):
        M=p*p*r
        fast=CauchyRows(BZ['Ring'](M),q)
        for _ in range(16):
            a=fmpz(rng.randrange(M))
            w=[pow(a,i,M) for i in range(q)]
            # Constant row here is intentionally periodic in the given array.
            ref=[(1+sum(w[i%q]*pow(q*i,-1,M) for i in range(1,q+1)))%M]
            ref.extend(sum(w[i]*pow(r0+q*i,-1,M) for i in range(q))%M
                       for r0 in range(1,q))
            assert fast.all(w)==ref
            k+=1
    msg('independent Cauchy scalar-row controls',k)


def independent_newton_controls():
    rng=Random(5329)
    count=0
    # Include nonreduced C and prime-power moduli. This compares a direct
    # determinant expansion over the same coefficient ring, not root sampling.
    for q in (3,5):
        for M in (121,143,169):
            r=BZ['Ring'](M)
            for _ in range(3):
                C=r.poly([rng.randrange(M),rng.randrange(M),1])
                a=r.poly([rng.randrange(M),rng.randrange(M)])
                b=[r.poly([rng.randrange(M),rng.randrange(M)]) for _ in range(q)]
                entries=[[b[(i-j)%q] if i>=j else (b[q+i-j]*a)%C
                          for j in range(q)] for i in range(q)]
                D=r.poly()
                for perm in permutations(range(q)):
                    t=r.poly([1])
                    for i,j in enumerate(perm):
                        t=(t*entries[i][j])%C
                    odd=sum(perm[i]>perm[j] for i in range(q) for j in range(i+1,q))%2
                    D=(D-t if odd else D+t)%C
                assert D==inner_norm(q,C,a,b)
                count+=1
    msg('independent composite-ring determinant controls',count)


def inverse_orientation_control():
    q,p=5,101
    z=pow(int(primitive_root(p)),(p-1)//(q*q),p)
    a=pow(z,q,p)
    R=rows(q,Z([-a,1])*Z([-pow(z,-1,p),1]))
    pw=[fmpz(pow(a,i,p)) for i in range(q)]
    global ANCHOR
    ANCHOR=(q,R,fmpz(p),pw,BZ['Ring'],False,0,False)
    assert orientation(1)[1]==[] and orientation(q-1)[1]==[(p,1)]
    ANCHOR=(q,R,fmpz(p),pw,BZ['Ring'],True,0,False)
    assert orientation(1)[1]==[(p,1)]
    msg('inverse-only oriented contact recovered by the paired direction',p,a,z)


def positive_controls():
    # q=5: two lower contacts and an aligned upper contact at a known
    # primitive 25th root mod 101. At 151 there are two lower contacts,
    # but no upper contact. Test the mixed composite carrier without
    # handing the decision algorithm its factorization.
    q=5
    p,r=101,151
    P=p*r
    roots=[]
    for ell in (p,r):
        z=pow(int(primitive_root(ell)),(ell-1)//25,ell)
        a=pow(z,5,ell)
        roots.append((a,pow(a,2,ell),z if ell==p else 1))
    vals=[(u+p*((v-u)*pow(p,-1,r)%r))%P for u,v in zip(*roots)]
    A=Z([1])
    for z in vals:
        A*=Z([-z,1])
    R,f,lo,W,M,bad,x=prepare(q,A,fmpz(1))
    assert bad%P==0
    rows0=higher_ranks(q,R,f,lo,fmpz(P))
    assert {ell for _,m,k in rows0 if k for ell in (p,r) if m%ell==0}=={101}
    V=Z([int(j%5==0) for j in range(21)]).resultant(A)
    assert gcd(int(W.gcd(V)),P)==101
    msg('synthetic two-contact CRT control',rows0)


def split_progression(q,bound):
    step=2*q
    n=(bound-1)//step
    flags=bytearray(b'\1')*(n+1)
    flags[0]=0
    for p in sieve.primerange(2,isqrt(bound)+1):
        if step%p==0:
            continue
        i=(-pow(step,-1,p))%p
        if 1+step*i==p:
            i+=p
        if i<=n:
            flags[i::p]=b'\0'*((n-i)//p+1)
    return (1+step*i for i,v in enumerate(flags) if v and 1+step*i>q*q)


def check_named_depth1(q,p):
    n=q*q
    assert p>n
    X=nmod_poly([0,1],p)
    F=nmod_poly([1]+[pow(j,-1,p) for j in range(1,n+1)],p)
    C=F.gcd(X.pow_mod(n,F)-1)
    assert C.degree()==1
    x=(-int(C[0]))%p
    M=p*p
    z=pow(x,p,M)
    assert z!=1 and pow(z,q,M)==1
    v=(1+sum(pow(z,j,M)*pow(j,-1,M) for j in range(1,n+1)))%M
    assert v%p==0 and v!=0
    msg('independent full stationary gcd and depth-one digit',q,p,x,v//p)


def bounded_lower_witness(q,W,L,bound):
    # With no rank>1 support any above-degree factor is split. At q=5
    # the rank>1 part consists only of the known split prime 31.
    from itertools import islice
    gen=split_progression(q,bound)
    M=strip(W,L)
    found=[]
    count=0
    while block:=list(islice(gen,1000)):
        count+=len(block)
        g=M.gcd(fmpz(prod(block)))
        if g!=1:
            for p in block:
                if g%p==0:
                    v=0
                    while M%p==0:
                        M//=p
                        v+=1
                    found.append((p,v))
    return count,found,M.is_square()


def integer_lower(q,L):
    # At a=1 the Cauchy numerator is the derivative of its denominator.
    def tree(fs):
        if len(fs)==1:
            return (fs[0],)
        k=len(fs)//2
        u,v=tree(fs[:k]),tree(fs[k:])
        return (u[0]*v[0],u,v)
    def evaluate(f,M):
        a=f%M[0]
        return [a[0]] if len(M)==1 else evaluate(a,M[1])+evaluate(a,M[2])
    D=tree([Z([q*j,1]) for j in range(q)])[0]
    M=tree([Z([-i,1]) for i in range(1,q)])
    u,v=evaluate(D.derivative(),M),evaluate(D,M)
    B=[fmpq(L)*(1+sum(fmpq(1,q*j) for j in range(1,q+1)))]
    B.extend(fmpq(L*a,b) for a,b in zip(u,v))
    assert all(c.denominator==1 for c in B)
    return Z([c.numerator for c in B])%Z([1]*q)


def audit(q,jobs,extent,paired,bound,cauchy):
    assert q>=3 and isprime(q)
    L=fmpz(lcm(*range(1,q*q+1)))
    f=Z([1]*q)
    if cauchy:
        lo=integer_lower(q,L)
        R=None
        if q<=29:
            _,A=harmonic(q)
            R=rows(q,A)
            assert Z([sum(row) for row in R])%f==lo
        W,M,bad,r=prepare_from_lo(q,f,lo,L)
    else:
        _,A=harmonic(q)
        R,f,lo,W,M,bad,r=prepare(q,A,L)
    if q in NORM_DIGITS:
        assert W.bit_length()==NORM_DIGITS[q]
    msg('anchor',q,'W bits',W.bit_length(),'M bits',M.bit_length(),
        'bad bits',bad.bit_length(),'above-degree part square?',strip(W,L).is_square())
    lrows=direct_low(q,q*q,L,W)
    assert all(k==0 for _,_,k in lrows)
    msg('complete low lower-support screen',q,lrows)
    global ANCHOR
    if M>1:
        pw=[fmpz(1)]
        for i in range(1,q):
            pw.append(pw[-1]*r%M)
        ANCHOR=(q,R,M,pw,BZ['Ring'],paired,L,cauchy)
        js=list(range(1,(q+1)//2)) if paired else [1,q-1]+list(range(2,q-1))
        if jobs>1:
            with get_context('fork').Pool(jobs) as pool:
                ret=list(pool.imap_unordered(orientation,js[:extent]))
        else:
            ret=[orientation(j) for j in js[:extent]]
        for j,hits,stats,rss in sorted(ret):
            assert not hits,hits
            msg('certified orientation',q,j,stats,rss)
    if bad>1:
        records=higher_ranks(q,R,f,lo,bad)
        assert all(k==0 for _,_,k in records)
        msg('higher-rank lower support',q,records)
    if extent>=((q-1)//2 if paired else q-1):
        assert not strip(W,L).is_square()
        msg('complete two-conductor split',q)
        if bound:
            assert bad==1 or (q==5 and bad==31**2)
            data=bounded_lower_witness(q,W,L,bound)
            msg('complete lower split sieve',q,bound,data)
            for p,v in data[1]:
                if v==1:
                    check_named_depth1(q,p)
        if q<=7:
            assert negative_high_control(q,A,f,lo,W,[])==1
    else:
        msg('partial orientation count',q,extent)


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('bezout_helper',type=Path)
    parser.add_argument('--q',nargs='+',type=int,default=[5,7,29,41])
    parser.add_argument('--jobs',type=int,default=1)
    parser.add_argument('--extent',type=int,default=1000)
    parser.add_argument('--separate',action='store_true')
    parser.add_argument('--bound',type=int,default=0)
    parser.add_argument('--dense',action='store_true')
    args=parser.parse_args()
    assert sha256(args.bezout_helper.read_bytes()).hexdigest()==HELPER_SHA
    BZ=run_path(str(args.bezout_helper))
    BZ['sanity']()
    positive_controls()
    independent_newton_controls()
    independent_cauchy_controls()
    inverse_orientation_control()
    for q in args.q:
        audit(q,args.jobs,args.extent,not args.separate,args.bound,not args.dense)
    msg('peak parent RSS KiB',getrusage(RUSAGE_SELF).ru_maxrss)
