#!/usr/bin/env python3
"""Composite-conductor angular projections and exact rational cuts."""
from argparse import ArgumentParser
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from math import gcd, isqrt, lcm, log2, prod
from resource import RUSAGE_SELF, getrusage
from time import monotonic

from flint import fmpz, fmpz_poly, nmod_poly
from sympy import Symbol, cyclotomic_poly, divisors, factorint, isprime

xx=Symbol('x')


@lru_cache(None)
def phi(d):
    p=cyclotomic_poly(d,xx,polys=True)
    return fmpz_poly([int(c) for c in reversed(p.all_coeffs())])


def phi_mod(d,p):
    return nmod_poly([int(c)%p for c in phi(d).coeffs()],p)


@lru_cache(None)
def groups(d):
    G=[g for g in range(1,d) if gcd(g,d)==1]
    h=len(G)
    k=1
    while h%2==0:
        h//=2
        k*=2
    S2=sorted(set(pow(g,h,d) for g in G))
    H=sorted(set(pow(g,k,d) for g in G))
    S=sorted(set(min(s,d-s) for s in S2))
    assert len(S2)==2*len(S) and len(H)==h and h*k==len(G)
    gen=next((g for g in H if all(pow(g,h//q,d)!=1 for q in factorint(h))),None)
    if gen is not None:
        assert {pow(gen,i,d) for i in range(h)}==set(H)
    return S,H,gen


def character_section(d):
    S,H,g=groups(d)
    if g is not None:
        return S,g,len(H)
    # At 441 choose the order-21 quotient on the 49 component;
    # sum over its odd kernel (of size 3) before projecting.
    assert d==441
    K=[h for h in H if h%49==1]
    g=next(h for h in H if h%9==1 and pow(h,21,d)==1 and
           pow(h,7,d)!=1 and pow(h,3,d)!=1)
    assert len(K)==3 and len(H)==63
    assert {k*pow(g,i,d)%d for k in K for i in range(21)}==set(H)
    return [s*k%d for s in S for k in K],g,21


def project(bits,h):
    F=nmod_poly(list(bits),2)%phi_mod(h,2)
    return tuple(int(c) for c in F.coeffs())


def chi(v,p):
    u=pow(int(v)%p,(p-1)//2,p)
    assert u in (1,p-1)
    return int(u!=1)


def split_word(d,p,z):
    S,g,h=character_section(d)
    D=pow(1-z,-len(S),p)
    return tuple(chi(D*prod(1-pow(z,s*pow(g,i,d)%d,p) for s in S),p)
                 for i in range(h))


def canonical_word(d,Z,C):
    S,g,h=character_section(d)
    D=pow(1-Z,-len(S),C)
    out=[]
    for i in range(h):
        u=D
        for s in S:
            u=u*(1-pow(Z,s*pow(g,i,d)%d,C))%C
        v=u.jacobi(C)
        assert v in (-1,1)
        out.append(int(v<0))
    return tuple(out)


def xor(a,b):
    assert len(a)==len(b)
    return tuple(x^y for x,y in zip(a,b))


def small_primes(B):
    s=bytearray(b"\1")*(B+1)
    s[0:2]=b"\0\0"
    for p in range(2,isqrt(B)+1):
        if s[p]:
            s[p*p::p]=b"\0"*((B-p*p)//p+1)
    return [i for i in range(2,B+1) if s[i]]


def split_flags(d,B):
    T=(B-1)//(2*d)
    s=bytearray(b"\1")*(T+1)
    s[0]=0
    for p in small_primes(isqrt(B)):
        if gcd(2*d,p)>1:
            continue
        j=max(1,(p*p+2*d-2)//(2*d))
        j+=(-pow(2*d,-1,p)-j)%p
        if j<=T:
            s[j::p]=b"\0"*((T-j)//p+1)
    return s


def split_primes(d,B):
    s=split_flags(d,B)
    j=s.find(1)
    while j!=-1:
        yield 2*d*j+1
        j=s.find(1,j+1)


def split_gcd(d,B,W):
    # Each p appears once, so chunk gcds are pairwise coprime.
    U=1
    V=fmpz(1)
    count=0
    for p in split_primes(d,B):
        V*=p
        count+=1
        if count%256==0:
            U*=W.gcd(V)
            V=fmpz(1)
    return count,U*W.gcd(V)


def normjet(F,A,H):
    r=F.degree()
    vals=[F.resultant(A+i*H) for i in range(r+1)]
    W=vals[0]
    j=Fraction(0)
    for k in range(1,r+1):
        vals=[b-a for a,b in zip(vals,vals[1:])]
        j+=Fraction(int(vals[0])*(1 if k%2 else -1),k)
    assert j.denominator==1
    return W,fmpz(j.numerator)


def mixed_reduce(A,d):
    rad=prod(factorint(d))
    m=d//rad
    F=phi(rad)
    v=[fmpz(0)]*d
    for i,c in enumerate(A.coeffs()):
        v[i%d]+=c
    out=[fmpz(0)]*(m*F.degree())
    for j in range(m):
        c=(fmpz_poly(v[j::m])%F).coeffs()
        for k,t in enumerate(c):
            out[j+k*m]=t
    return fmpz_poly(out)


def mixed_jet(d,A,J):
    # Relative prime-power Galois products over an arbitrary squarefree
    # base, with the first jet carried modulo T².
    X=fmpz_poly([0,1])
    F=phi(d)
    A%=F
    J%=F
    for p,e in factorint(d).items():
        for _ in range(e-1):
            def act(A,g):
                c=[fmpz(0)]*d
                for i,a in enumerate(A.coeffs()):
                    c[i*g%d]+=a
                return mixed_reduce(fmpz_poly(c),d)
            def mul(U,V):
                B,C=U
                D,E=V
                return mixed_reduce(B*D,d),mixed_reduce(B*E+C*D,d)
            g=1+d//p
            def segment(k):
                if k==1:
                    return A,J
                V=segment(k//2)
                m=pow(g,k//2,d)
                W=mul(V,tuple(act(x,m) for x in V))
                if k%2:
                    m=pow(g,k-1,d)
                    W=mul(W,(act(A,m),act(J,m)))
                return W
            B,C=segment(p)
            assert all(v==0 for i,v in enumerate(B.coeffs()) if i%p)
            assert all(v==0 for i,v in enumerate(C.coeffs()) if i%p)
            A,J=fmpz_poly(B.coeffs()[::p]),fmpz_poly(C.coeffs()[::p])
            d//=p
    if not J:
        return phi(d).resultant(A),fmpz(0)
    return normjet(phi(d),A,J)


def digest(v):
    return sha256(int(v).to_bytes((v.bit_length()+7)//8,"big")).hexdigest()


def vr(j,p):
    assert j
    e=0
    while j%p==0:
        j//=p
        e+=1
    return e,j


def leading(n,p):
    a=int((n.bit_length()-1)/log2(p))
    P=p**a
    while P*p<=n:
        P*=p
        a+=1
    while P>n:
        P//=p
        a-=1
    return a,P,n//P


def literal_local(n,p,r):
    a,P,b=leading(n,p)
    mod=p*p
    t=pow(r,p,mod)
    f=0
    for j in range(n,0,-1):
        v,u=vr(j,p)
        f=(f*t+p**(a-v)*pow(u,-1,mod))%mod
    f=(f*t+P)%mod
    return vr(f,p)


def strict(n):
    M=1<<(n.bit_length()-1)
    return 6*M<4*n<7*M


def exact_441(B):
    n=441
    assert strict(n)
    L=lcm(*range(1,n+1))
    A=fmpz_poly([L]+[L//i for i in range(1,n+1)])
    Ws={}
    for d in divisors(n):
        if d>1:
            F=phi(d)
            Ws[d]=F.resultant(A%F)
    for d,expected in ((21,(1,1)),(147,(0,0,1,0,0,1,0,0,0,0,1)),
                       (441,(0,0,0,1,1,1,1,1,0,1,0,1))):
        F=phi(d)
        U=A%F
        W,J=mixed_jet(d,U,fmpz_poly([1]))
        Q,K=mixed_jet(d,U,fmpz_poly([0,1]))
        if d<200:
            assert (W,J)==normjet(F,U,fmpz_poly([1]))
            assert (Q,K)==normjet(F,U,fmpz_poly([0,1]))
        assert W==Q==Ws[d] and W>0
        assert W.gcd(J)==W.gcd(prod(Ws[c] for c in Ws if c!=d))==W.gcd(d)==1
        z=K*pow(J,-1,W)%W
        assert pow(z,d,W)==1
        assert all(W.gcd(pow(z,d//q,W)-1)==1 for q in factorint(d))
        t=monotonic()
        count,P=split_gcd(d,B,W)
        ps=factorint(int(P))
        assert all(e==1 and isprime(p) for p,e in ps.items())
        R=W
        word=(0,)*character_section(d)[2]
        for p in ps:
            root=int(z%p)
            vv=0
            while R%p==0:
                R//=p
                vv+=1
            assert vv==1
            depth,digit=literal_local(n,p,root)
            assert depth==vv
            raw=split_word(d,p,root)
            word=xor(word,raw)
            print("441 contact",d,p,root,vv,digit,raw,flush=True)
        proj=project(word,len(word))
        high=canonical_word(d,z,R)
        assert high==word
        assert project(high,len(word))==proj
        print("441 certificate",d,"bound",B,"prime count",count,"private cuts both one",
              "norm digest",digest(W),"cofactor projection",proj,"seconds",round(monotonic()-t,3),flush=True)
        if B in (10**9,10**10):
            totals={10**9:{21:4236775,147:605292,441:201550},
                    10**10:{21:37919035,147:5415880,441:1805357}}
            assert (count,tuple(sorted(ps)))==(totals[B][d],
                     {21:(43,2328691),147:(828579319,),441:(883,434827)}[d])
            assert proj==expected


def divided_digit_tower(n,p,r):
    # Exact p² evaluation for a>=2, using geometric moments for the
    # second band. The top band has fewer than p terms.
    a,P,b=leading(n,p)
    assert a>=2
    M=p*p
    t=pow(r,p,M)
    x=pow(t,p**a,M)
    A=sum(pow(j,-1,M)*pow(x,j,M) for j in range(1,b+1))%M
    z=pow(t,P//p,p)
    A0,c=divmod(n//(P//p),p)
    y=pow(z,p,p)
    assert y!=1
    u=(pow(y,A0,p)-1)*pow(y-1,-1,p)%p
    v=(u+pow(y,A0,p))%p
    S=sum((v if j<=c else u)*pow(j,-1,p)*pow(z,j,p) for j in range(1,p))
    A=(A+p*(S%p))%M
    assert A%p==0
    return A//p


def tower_census(B):
    n=441*43**28
    assert strict(n)
    count=0
    hits=[]
    W=(0,0,0)
    for p in split_primes(21,B):
        count+=1
        a,P,b=leading(n,p)
        assert a>=2
        C=[0]*21
        v=[0,1]
        C[1]=1
        for j in range(2,b+1):
            v.append((-(p//j)*v[p%j])%p)
            C[j%21]=(C[j%21]+v[-1])%p
        G=phi_mod(21,p).gcd(nmod_poly(C,p))
        for x,_ in G.roots():
            x=int(x)
            digit=divided_digit_tower(n,p,x)
            assert digit
            W=xor(W,split_word(21,p,x))
            hits.append((p,x,digit))
    assert hits==[(43,13,33)]
    proj=project(W,3)
    assert proj==(1,1)
    if B==10**6:
        assert count==6530
    print("441*43^28",B,"prime count",count,hits,"projection",proj,flush=True)
    # The h=0 p² witness and full tame grid, reused in all inflation levels.
    assert literal_local(441,43,13)==(1,34)
    assert leading(n,43)[0]==29 and divided_digit_tower(n,43,13)==33
    X=nmod_poly([0,1],43)
    H=nmod_poly([0]+[pow(i,-1,43) for i in range(1,11)],43)
    assert int(H(1))==11 and H.gcd(X.pow_mod(441,H)-1)==X-13
    assert pow(13,21,43)==1 and pow(13,7,43)!=1 and pow(13,3,43)!=1


def residue_rows(d,p):
    # Independent local model: every irreducible orbit of the
    # reduced primitive grid, including ramified reductions.
    S,H,g=groups(d)
    assert g is not None and len(H)>1
    d0=d
    while d0%p==0:
        d0//=p
    X=nmod_poly([0,1],p)
    if d0==1:
        fs=[X-1]
    else:
        fs=[f for f,k in phi_mod(d0,p).factor()[1] if k==1]
    for F in fs:
        f=F.degree()
        rows=[]
        for s in S:
            row=[]
            for h in H:
                a=s*h%d
                if d0==1:
                    bit=chi(a,p)
                else:
                    z=X%F
                    M=(p**f-1)//2
                    foo=(1-z.pow_mod(a,F)).pow_mod(M,F)
                    bar=(1-z).pow_mod(M,F)
                    assert foo.degree()==bar.degree()==0 and int(foo[0]) in (1,p-1)
                    assert int(bar[0]) in (1,p-1)
                    bit=int(foo!=bar)
                row.append(bit)
            rows.append(row)
        yield f,rows,tuple(sum(a)%2 for a in zip(*rows))


def local_controls():
    hit_mixed=hit_ramified=0
    total=0
    for d in (21,33,35,45,65,105,147):
        for p in small_primes(83):
            if p==2:
                continue
            for f,rows,w in residue_rows(d,p):
                total+=1
                if d%p==0:
                    assert len(set(w))==1
                elif f!=1:
                    # H need not be cyclic to test the stronger constant conclusion,
                    # but here each listed H is cyclic and the projection applies.
                    H=groups(d)[1]
                    g=groups(d)[2]
                    ww=[w[H.index(pow(g,i,d))] for i in range(len(H))]
                    assert not project(ww,len(H))
                if d==21 and p==7:
                    assert w==(1,1,1)
                    hit_ramified+=1
                if d==21 and p==13:
                    assert w==(0,0,0) and any(any(row) for row in rows)
                    hit_mixed+=1
    assert hit_mixed and hit_ramified
    for d,B in ((21,20000),(147,60000)):
        assert all(isprime(p) for p in split_primes(d,B))
        assert list(split_primes(d,B))==[p for p in small_primes(B) if p%d==1]
    print("finite-field orbit controls",total,"mixed involution",hit_mixed,
          "ramified nonzero constants",hit_ramified,flush=True)


if __name__=="__main__":
    a=ArgumentParser()
    a.add_argument("--bound",type=int,default=10**9)
    a.add_argument("--tower-bound",type=int,default=10**6)
    a.add_argument("--skip-tower",action="store_true")
    r=a.parse_args()
    t=monotonic()
    local_controls()
    exact_441(r.bound)
    if not r.skip_tower:
        tower_census(r.tower_bound)
    print("s, KiB",round(monotonic()-t,2),getrusage(RUSAGE_SELF).ru_maxrss,flush=True)
