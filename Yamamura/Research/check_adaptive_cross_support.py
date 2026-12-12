"""Prime-support gcd trees over composite moduli; streamed cross-conductor check."""
from argparse import ArgumentParser
from math import prod
from pathlib import Path
from random import Random
from resource import getrusage, RUSAGE_SELF
from time import monotonic

from flint import fmpz, fmpz_poly, fmpz_mod_poly_ctx, fmpz_mod_ctx, nmod_poly
from sympy import primitive_root, primerange

def mkgcd(a,b):
    return fmpz(a).gcd(b)

def saturate(M,g):
    """Largest divisor of M supported on primes dividing g, given g|M."""
    s,t=fmpz(g),M//g
    while (h:=mkgcd(s,t))!=1:
        s*=h
        t//=h
    assert s*t==M and mkgcd(s,t)==1
    return s,t


def degree_partition(A,B,M,stats=None):
    """Return (coprime full-prime-power modulus, monic gcd residue) pieces.
    A gcd need only reduce correctly at each underlying prime, not mod p^a.
    Empty gcd encodes both polynomials zero.
    """
    if stats is None:stats=dict(nodes=0,divs=0,drops=0)
    out=[]
    def run(A,B,M):
        stats['nodes']+=1
        if M==1:return
        C=fmpz_mod_poly_ctx(M)
        a,b=C(A),C(B)
        while True:
            if b.is_zero():
                if a.is_zero():
                    out.append((M,[]));return
                a,b=b,a
            c=fmpz(int(b.leading_coefficient()))
            g=c.gcd(M)
            if g!=1:
                S,T=saturate(M,g)
                tail=[fmpz(int(z)) for z in list(b)[:-1]]
                if T!=1:
                    run([fmpz(int(z)) for z in a],tail,S)
                    run([fmpz(int(z)) for z in a],[fmpz(int(z)) for z in b],T)
                    return
                b=C(tail)
                stats['drops']+=1
                continue
            if a.is_zero() or b.degree()==0:
                out.append((M,[fmpz(int(z)) for z in b.monic()]))
                return
            a,b=b,a%b
            stats['divs']+=1
    run(A,B,fmpz(M))
    assert prod(m for m,_ in out)==M
    assert all(mkgcd(m,n)==1 for i,(m,_) in enumerate(out) for n,_ in out[:i])
    return out


def known_prime_controls():
    # The artificial inputs deliberately have nilpotent leading coefficients,
    # accidental degree drops, multiple roots, and composite modulus splits.
    ps=[3,5,7,11,13,17,19]
    rng=Random(322391)
    hist={'nodes':0,'divs':0,'drops':0}
    for _ in range(300):
        M=prod(p**rng.randint(1,6) for p in ps)
        v=10 if rng.random()<0.5 else M
        A=[rng.randrange(v)*rng.choice([1,1,3,5,15,7,11]) for _ in range(rng.randrange(11))]
        B=[rng.randrange(v)*rng.choice([1,1,3,5,15,7,11]) for _ in range(rng.randrange(11))]
        P=degree_partition(A,B,M,hist)
        for p in ps:
            (m,g),=[(m,g) for m,g in P if m%p==0]
            assert M%m==0 and (M//m)%p!=0
            assert nmod_poly(A,p).gcd(nmod_poly(B,p))==nmod_poly([int(t%p) for t in g],p)
    print('300 support-tree cases / 2100 field gcd checks:',hist,flush=True)


def data(q,mark,do_resultant=True):
    n=q*q
    L=fmpz(1)
    for j in range(2,n+1):L=L.lcm(j)
    f=[L+L//n]+[L//i for i in range(1,n)]
    rows=[[f[i] for i in range(j,n,q)] for j in range(q)]
    P=fmpz_poly([1]*q)
    lower=fmpz_poly([sum(row) for row in rows])%P
    mark('coefficients initialized')
    M=abs(P.resultant(lower)) if do_resultant else None
    if M is not None:
        assert M>1
        mark('lower modulus '+str(M.bit_length())+' bits')
    return rows,P,lower,M,L


def lower_orbit_adj(q,A,mark,block=0):
    def fold(C):
        a=[fmpz(0)]*q
        for i,c in enumerate(C):a[i%q]+=c
        z=a[-1]
        return fmpz_poly([a[i]-z for i in range(q-1)])
    def twist(C,k):
        a=[fmpz(0)]*q
        for i,c in enumerate(C):a[i*k%q]=c
        z=a[-1]
        return fmpz_poly([a[i]-z for i in range(q-1)])
    def mul(a,b):
        if not block or max(len(a),len(b))<=block:return fold(a*b)
        F=[fmpz(0)]*q
        for i in range(0,len(a),block):
            u=fmpz_poly([a[j] for j in range(i,min(i+block,len(a)))])
            for j in range(0,len(b),block):
                v=fmpz_poly([b[k] for k in range(j,min(j+block,len(b)))])
                for k,t in enumerate(u*v):F[(i+j+k)%q]+=t
        return fold(F)
    g=int(primitive_root(q))
    def orbit(n):
        if n==1:return A
        h=n//2
        b=orbit(h)
        c=mul(b,twist(b,pow(g,h,q)))
        if q>=100:mark("lower orbit multiplication",n,len(c))
        return mul(c,twist(A,pow(g,2*h,q))) if n%2 else c
    h=(q-1)//2
    # HJ are the two products sharing all but the initial factor.
    # The final products are queried only at the entries that give
    # W and the singleton coordinate; no whole adjugate is formed.
    J=twist(orbit(h-1),g) if h>1 else fmpz_poly([1])
    H=mul(A,J)
    R=twist(H,pow(g,h,q))
    mark('lower half-orbits available',len(H),len(J))
    def at(B,i):
        return sum((B[j]*R[(i-j)%q] for j in range(q-1)),fmpz(0))
    M=at(H,0)-at(H,q-1)
    mark('integer orbit norm',M.bit_length())
    assert M>1
    tail=at(J,q-1)
    B0=at(J,0)-tail
    T0=tail-at(J,q-2)
    pending,piece=saturate(M,mkgcd(M,B0))
    out=[]
    if piece!=1:
        C=fmpz_mod_ctx(piece)
        root=fmpz(int(C(T0)/C(B0)))
        assert saturate(piece,mkgcd(pow(root,q,piece)-1,piece))[0]==piece
        assert (root-1).gcd(piece)==1
        out.append((piece,[-root,1]))
    if pending!=1:out.append((pending,[]))
    assert prod(m for m,_ in out)==M
    mark('adjugate support chart bits',[(m.bit_length(),len(g)-1) for m,g in out])
    return M,out


def fold_binomial(rows,weights,M):
    # Dot products use the original relatively small integer row coefficients,
    # not Horner multiplication of two norm-size residue classes.
    return [sum(c*x for c,x in zip(row,weights))%M for row in rows]


def product_tree(leaves,lo=0):
    if len(leaves)==1:
        return (leaves[0],lo,None,None)
    m=len(leaves)//2
    a,b=product_tree(leaves[:m],lo),product_tree(leaves[m:],lo+m)
    return a[0]*b[0], None, a, b


class CauchyFold:
    def __init__(self,q,L,rootmod):
        self.q=q
        self.L=L
        self.den=product_tree([fmpz_poly([q*i,1]) for i in range(q)])
        self.pts=product_tree([fmpz_poly([-j,1]) for j in range(1,q)])
        self.frac=[]
        for j in range(1,q):
            a=self.den[0](j)
            g=a.gcd(L)
            self.frac.append((L//g,a//g))
        assert rootmod.gcd(L)==1

    def fold(self,rows,weights,M):
        def numerator(node):
            _,ix,a,b=node
            if ix is not None:return fmpz_poly([weights[ix]])
            return numerator(a)*b[0]+numerator(b)*a[0]
        vals=[fmpz(0)]*(self.q-1)
        def evaluate(P,node):
            h,ix,a,b=node
            R=P%h
            if ix is not None:vals[ix]=R[0]
            else:
                evaluate(R,a)
                evaluate(R,b)
        evaluate(numerator(self.den),self.pts)
        out=[sum(c*x for c,x in zip(rows[0],weights))%M]
        for (c,den),val in zip(self.frac,vals):
            z=c*val
            # Invert the huge modulus modulo the tiny denominator,
            # instead of multiplying two norm-size modular residues.
            w=(-z*pow(int(M%den),-1,int(den)))%den if den>1 else fmpz(0)
            h=z+M*w
            assert h%den==0
            out.append(h//den%M)
        return out


def binomial_product(a,b,q,r,M,block=0):
    # Fold a canonical integer product by X^q=r.
    F=fmpz_poly(a)
    G=fmpz_poly(b)
    if not block or max(len(F),len(G))<=block:
        h=F*G
    else:
        R=[fmpz(0)]*(2*q-1)
        for i in range(0,len(F),block):
            u=fmpz_poly([F[j] for j in range(i,min(i+block,len(F)))])
            for j in range(0,len(G),block):
                v=fmpz_poly([G[k] for k in range(j,min(j+block,len(G)))])
                for k,t in enumerate(u*v):R[i+j+k]+=t
        h=fmpz_poly(R)
    return [(h[i]+r*h[i+q])%M for i in range(q)]


def binomial_orbit(a,q,r,M,powers,block):
    def shift(v,k):
        return [(z*powers[j*k%q])%M for j,z in enumerate(v)]
    def mul(u,v):
        return binomial_product(u,v,q,r,M,block)
    def orbit(n):
        if n==1:return a
        half=n//2
        b=orbit(half)
        c=mul(b,shift(b,half))
        return mul(c,shift(a,2*half)) if n%2 else c
    return orbit(q)


def cross_singleton(q,rows,M,root,mark,maxphase=None,cauchy=None,batch=1,norm=False,block=0):
    # Root validity is needed only modulo every prime dividing M.
    # The prime-power support tree provides it even if r^q≠1 mod M.
    powers=[fmpz(1)]
    for _ in range(1,q):powers.append(powers[-1]*root%M)
    safe=M
    bad=fmpz(1)
    H={'nodes':0,'divs':0,'drops':0}
    last=(q-1) if maxphase is None else min(maxphase,q-1)
    for lo in range(1,last+1,batch):
        if safe==1:break
        hi=min(last,lo+batch-1)
        def fold(k):
            weights=[powers[(k*j)%q]%safe for j in range(q)]
            b=cauchy.fold(rows,weights,safe) if cauchy else fold_binomial(rows,weights,safe)
            if cauchy and q<=13:assert b==fold_binomial(rows,weights,safe)
            return b
        if batch==1 and not norm:
            h=[-powers[lo]%safe]+[0]*(q-1)+[1]
            b=fold(lo)
        else:
            h=[-root%safe]+[0]*(q-1)+[1]
            prodpol=[fmpz(1)]
            smallpow=[x%safe for x in powers]
            for k in range(lo,hi+1):
                shifted=[fmpz(0)]*q
                for a,c in enumerate(fold(k)):
                    j,m=divmod(a*k,q)
                    shifted[m]=(c*smallpow[j])%safe
                prodpol=binomial_product(prodpol,shifted,q,root%safe,safe,block)
            b=prodpol
        mark('fold phase batch',lo,hi)
        if norm:
            r=root%safe
            coef=binomial_orbit(b,q,r,safe,smallpow,block)
            # True at each residue field; the nonconstant part
            # need not vanish at prime-power precision.
            gone,_=saturate(safe,coef[0].gcd(safe))
            if q<=13:
                items=degree_partition(h,b,safe,H)
                assert gone==prod(m for m,g in items if len(g)!=1)
        else:
            items=degree_partition(h,b,safe,H)
            gone=prod(m for m,g in items if len(g)!=1)
        safe//=gone
        bad*=gone
        mark(f'phase {lo}..{hi} completed; removed {gone.bit_length() if gone>1 else 0} bits; {H}')
    return safe,bad,last==q-1 or safe==1


def direct_controls(q,M,good,bad,unknown):
    n=q*q;L=fmpz(1)
    for j in range(2,n+1):L=L.lcm(j)
    A=fmpz_poly([L]+[L//j for j in range(1,n+1)])
    U=fmpz_poly([int(j%q==0) for j in range(n-q+1)])
    G=M.gcd(U.resultant(A%U))
    x,y=saturate(M,G)
    assert good.gcd(x)==1 and bad.gcd(y)==1 and good*bad*unknown==M
    print('direct upper resultant check',q,'exact bad support',x,'degree>1 or untested',unknown,flush=True)


def run(q,maxphase,lower_only=False,use_cauchy=False,adj=False,batch=1,norm=False,block=0,cache=None):
    t=monotonic()
    def mark(*a):print(q,*a,'elapsed',round(monotonic()-t,3),
                       'rss KiB',getrusage(RUSAGE_SELF).ru_maxrss,flush=True)
    rows,P,lower,M,L=data(q,mark,not adj)
    if adj:
        if cache is not None and cache.exists():
            with cache.open() as inp:
                M=fmpz(int(inp.readline(),16))
                parts=[(fmpz(int(m,16)),[fmpz(int(x,16)) for x in xs])
                       for m,*xs in (line.split() for line in inp)]
            assert prod(m for m,g in parts)==M
            mark('restored LOCAL benchmark partition (not a substitute for recomputing lower identities)')
        else:
            M,parts=lower_orbit_adj(q,lower,mark,block)
            if cache is not None:
                with cache.open('w') as out:
                    out.write(hex(int(M))+'\n')
                    for m,g in parts:out.write(' '.join(hex(int(z)) for z in [m,*g])+'\n')
        if q<=13:assert M==abs(P.resultant(lower))
    else:
        H=dict(nodes=0,divs=0,drops=0)
        parts=degree_partition(list(P),list(lower),M,H)
        mark('lower partition',[(m.bit_length(),len(g)-1) for m,g in parts],H)
    assert M%q
    if q>=100:
        # Three inexpensive independent checks on the integer norm.
        checks=[]
        for p in [65537,1000003,1000033]:
            assert p>q*q
            Q=nmod_poly([1]*q,p)
            ll=int(L%p)
            F=nmod_poly([(ll*(int(j==0)+sum(pow(i,-1,p) for i in
                          range(j or q,q*q+1,q))))%p for j in range(q)],p)
            assert int(M%p)==int(Q.resultant(F%Q))
            checks.append(p)
        print('independent lower modular resultant checks',checks,flush=True)
        if q==233:
            ans=[]
            for p in primerange(2,q*q+1):
                if M%p==0:
                    v=0
                    a=M
                    while a%p==0:
                        a//=p
                        v+=1
                    ans.append((p,v))
            assert ans==[(467,1)]
            mark('complete lower prime scan through the degree',ans)
    good=bad=unknown=fmpz(1)
    for m,g in parts:
        # A linear gcd over each prime residue field means one actual lower
        # contact, independent of its valuation. Higher degrees stay open.
        if lower_only or len(g)!=2:
            assert len(g)!=1
            unknown*=m
            continue
        small,large=saturate(m,L.gcd(m)) if use_cauchy else (m,fmpz(1))
        for val in (small,large):
            if val==1:continue
            cf=CauchyFold(q,L,val) if val==large and use_cauchy else None
            s,b,complete=cross_singleton(q,rows,val,-g[0]%val,mark,maxphase,cf,batch,norm,block)
            if complete:good*=s
            else:unknown*=s
            bad*=b
    assert good*bad*unknown==M
    mark('final support factors: good/bad/unknown bits',
         [x.bit_length() for x in (good,bad,unknown)],
         'good is nonsquare', not good.is_square())
    if q<=13:direct_controls(q,M,good,bad,unknown)
    return good,bad,unknown


if __name__=='__main__':
    ap=ArgumentParser()
    ap.add_argument('--q',type=int,nargs='+',default=[5,7,11,13])
    ap.add_argument('--maxphase',type=int)
    ap.add_argument('--lower-only',action='store_true')
    ap.add_argument('--cauchy',action='store_true')
    ap.add_argument('--adjugate',action='store_true')
    ap.add_argument('--batch',type=int,default=1)
    ap.add_argument('--norm',action='store_true')
    ap.add_argument('--block',type=int,default=0)
    ap.add_argument('--cache',type=Path,help='local performance checkpoint, not a trusted proof input')
    a=ap.parse_args()
    known_prime_controls()
    for q in a.q:
        assert q>=3 and all(q%p for p in range(2,int(q**.5)+1))
        run(q,a.maxphase,a.lower_only,a.cauchy,a.adjugate,a.batch,a.norm,a.block,a.cache)
