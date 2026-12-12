#!/usr/bin/env python3
"""Exact cubic norm jets and support cuts; no factorization of the large norms."""
from hashlib import sha256
from math import isqrt, lcm, prod
from argparse import ArgumentParser
from random import Random
from time import monotonic
from resource import RUSAGE_SELF, getrusage

from flint import fmpz, fmpz_poly
from sympy import isprime, factorint, primitive_root


X=fmpz_poly([0,1])


def cyclo(d):
    assert d>=3 and d%3==0
    return X**(2*(d//3))+X**(d//3)+1


def split(A):
    return tuple(fmpz_poly(A.coeffs()[i::3]) for i in range(3))


def step(A,J,d):
    """Descend a polynomial pencil modulo T^2 to conductor d/3."""
    u,v,w=split(A)
    ut,vt,wt=split(J)
    F=cyclo(d//3)
    u2,v2,w2=u*u,v*v,w*w
    b=(u2*u+X*v2*v+X**2*w2*w-3*X*u*v*w)%F
    t=(3*(u2*ut+X*v2*vt+X**2*w2*wt-X*(ut*v*w+u*vt*w+u*v*wt)))%F
    return b,t


def conjugate(A,e,d,F):
    # Substitute X^(1+e*d/3), reducing X^d=1 and then Phi_d=0.
    out=[fmpz(0)]*d
    for i,c in enumerate(A.coeffs()):
        out[(i*e)%d]+=c
    return fmpz_poly(out)%F


def alternative_step(A,J,d):
    # Independent replay: multiply three conjugates instead of using
    # the cubic formula, then read the coefficients at multiples of 3.
    F=cyclo(d)
    B=conjugate(A,1+d//3,d,F)
    C=conjugate(A,1+2*d//3,d,F)
    V=conjugate(J,1+d//3,d,F)
    W=conjugate(J,1+2*d//3,d,F)
    a,b,c=A*B%F,A*C%F,B*C%F
    R=a*C%F
    S=(a*W+b*V+c*J)%F
    assert all(x==0 for i,x in enumerate(R.coeffs()) if i%3)
    assert all(x==0 for i,x in enumerate(S.coeffs()) if i%3)
    return fmpz_poly(R.coeffs()[::3]),fmpz_poly(S.coeffs()[::3])


def normjet(A,J,d,stepper=step):
    P=cyclo(d)
    A=A%P
    J=J%P
    while d>3:
        A,J=stepper(A,J,d)
        d//=3
    a,b=A[0],A[1]
    c,e=J[0],J[1]
    return a*a-a*b+b*b,2*a*c-a*e-b*c+2*b*e


def harmonic(n):
    L=lcm(*range(1,n+1))
    return L,fmpz_poly([L]+[L//k for k in range(1,n+1)])


def digest(a):
    return sha256(int(a).to_bytes((a.bit_length()+7)//8,'big')).hexdigest()


def small_primes(B):
    s=bytearray(b"\1")*(B+1)
    s[0:2]=b"\0\0"
    for p in range(2,isqrt(B)+1):
        if s[p]:
            s[p*p::p]=b"\0"*((B-p*p)//p+1)
    return [p for p in range(2,B+1) if s[p]]


def split_flags(d,T):
    """Sieve p=2*d*t+1 for 1 <= t <= T and odd conductor d."""
    B=2*d*T+1
    s=bytearray(b"\1")*(T+1)
    s[0]=0
    for ell in small_primes(isqrt(B)):
        if ell==2 or d%ell==0:
            continue
        t0=max(1,(ell*ell+2*d-2)//(2*d))
        t0+=(-pow(2*d,-1,ell)-t0)%ell
        if t0<=T:
            s[t0::ell]=b"\0"*((T-t0)//ell+1)
    return s


def split_primorial(d,T):
    s=split_flags(d,T)
    # Online balanced product tree, holding O(log(number of primes))
    # exact integers. The same function works when the product is bigger
    # than the stationary norm.
    S=[]
    count=0
    j=s.find(1)
    while j!=-1:
        a=fmpz(2*d*j+1)
        count+=1
        t=count
        while t%2==0:
            a*=S.pop()
            t//=2
        S.append(a)
        j=s.find(1,j+1)
    return count,prod(S,start=fmpz(1))


def fold_prime_power(A,d,q):
    """Monic cyclotomic remainder via the short sparse relations."""
    m=d//q
    if A.degree()<d-m:
        return A
    c=A.coeffs()
    v=c[:d]
    if len(v)<d:
        v+= [fmpz(0)]*(d-len(v))
    for k in range(d,len(c)):
        v[k%d]+=c[k]
    tail=v[d-m:]
    return fmpz_poly([v[k]-tail[k%m] for k in range(d-m)])


def prime_square_normjet(A,J,q,level):
    """General conjugate-product norm and tangent, independent of cubic formula."""
    def red(A,d):
        return fold_prime_power(A,d,q)
    def act(A,e,d):
        out=[fmpz(0)]*d
        for i,c in enumerate(A.coeffs()):
            out[(i*e)%d]+=c
        return red(fmpz_poly(out),d)
    def mul(U,V,d):
        a,b=U
        c,e=V
        return red(a*c,d),red(a*e,d)+red(b*c,d)
    def segment(A,J,d,g,k):
        if k==1:
            return A,J
        half=segment(A,J,d,g,k//2)
        t=pow(g,k//2,d)
        R=mul(half,tuple(act(x,t,d) for x in half),d)
        if k%2:
            t=pow(g,k-1,d)
            R=mul(R,(act(A,t,d),act(J,t,d)),d)
        return R
    d=q**level
    A,J=red(A,d),red(J,d)
    if level==2:
        A,J=segment(A,J,d,1+q,q)
        assert all(z==0 for i,z in enumerate(A.coeffs()) if i%q)
        assert all(z==0 for i,z in enumerate(J.coeffs()) if i%q)
        A=fmpz_poly(A.coeffs()[::q])
        J=fmpz_poly(J.coeffs()[::q])
        d=q
    T,U=segment(A,J,d,int(primitive_root(q)),q-1)
    assert T.degree()==U.degree()==0
    return T[0],U[0]


def audit_squares(qs):
    # A falsification panel for the top isolation condition; unlike
    # prime_square_controls, this need not assume Q3 or coprimality.
    for q in qs:
        assert isprime(q) and q%2
        _,A=harmonic(q*q)
        H,J=prime_square_normjet(A,fmpz_poly([1]),q,2)
        W,D=prime_square_normjet(A,fmpz_poly([1]),q,1)
        print("audited square",q,"same/cross top gcds",H.gcd(J),H.gcd(W),
              "same lower gcd",W.gcd(D),flush=True)


def prime_square_controls(qs,bound):
    for q in qs:
        assert isprime(q)
        n=q*q
        M=1<<(n.bit_length()-1)
        assert 6*M<4*n<7*M
        _,A=harmonic(n)
        D=fmpz_poly([1])
        t=monotonic()
        H,J=prime_square_normjet(A,D,q,2)
        W,_=prime_square_normjet(A,D,q,1)
        G1,G2=H.gcd(J),H.gcd(W)
        print("square cuts",q,"norm bits",H.bit_length(),"gcds",G1,G2,
              "seconds",round(monotonic()-t,3),flush=True)
        assert G1==G2==1 and H>0
        cap=(bound-1)//(2*n)
        count,P=split_primorial(n,cap)
        G=H.gcd(P)
        R=H
        removed=[]
        for p in factorint(int(G)):
            assert isprime(p) and p<=bound and p%n==1
            v=0
            while R%p==0:
                R//=p
                v+=1
            removed.append((p,v))
        assert R.gcd(P)==1 and R.gcd(W)==1
        mark=None
        for ell in small_primes(1000):
            u=int(R%ell)
            if ell>2 and pow(u,(ell-1)//2,ell)==ell-1:
                mark=(ell,u)
                break
        assert mark is not None
        print("isolated q square",q,"split primes",count,"removed",removed,
              "nonsquare residue",mark,"odd rational witness >",bound,flush=True)


def angular_witness(A,top,J):
    # A second jet direction recovers the unique root modulo the
    # entire top norm, not just modulo the individual rational primes.
    n=6561
    B,K=normjet(A,X,n)
    assert B==top and top.gcd(J)==1
    z=(K*pow(J,-1,top))%top
    y=pow(z,n//3,top)
    assert (y*y+y+1)%top==0 and z%45205291==25747826
    r=top//45205291
    J2=(1+z).jacobi(top)
    JC=(1+z).jacobi(r)
    print("global root and angular jacobi",digest(z),J2,JC,flush=True)
    assert (J2,JC)==(1,-1)


def all_levels(W,J,bound=1000000000):
    Ptot=prod(W)
    for i,(H,C) in enumerate(zip(W,J)):
        d=3**(i+1)
        assert H.gcd(C)==1 and H.gcd(Ptot//H)==1
        T=(bound-1)//(2*d)
        count,P=split_primorial(d,T)
        R=H
        removed=[]
        for p in factorint(int(H.gcd(P))):
            v=0
            while R%p==0:
                R//=p
                v+=1
            removed.append((p,v))
        assert R.gcd(P)==1
        ell,u=next((ell,int(R%ell)) for ell in small_primes(1000)
                   if ell>2 and pow(int(R%ell),(ell-1)//2,ell)==ell-1)
        print("packet isolation",d,"split primes",count,"removed",removed,
              "cofactor sign",(ell,u),flush=True)


def quick_controls():
    R=Random(6561)
    c=0
    for d in (3,9,27,81):
        M=cyclo(d)
        for _ in range(12):
            A=fmpz_poly([R.randrange(-35,36) for _ in range(d+7)])
            B=fmpz_poly([R.randrange(-8,9) for _ in range(d-1)])
            h,j=normjet(A,B,d)
            assert (h,j)==normjet(A,B,d,alternative_step)
            assert h==M.resultant(A)
            # Exact interpolation for a truly independent first jet.
            # [t]P(t) for deg P<=n, using the q-shell in both directions.
            r=M.degree()
            vals=[M.resultant(A+B*k) for k in range(r+1)]
            from fractions import Fraction
            S=Fraction(0)
            for k in range(1,r+1):
                vals=[b-a for a,b in zip(vals,vals[1:])]
                S+=Fraction((1 if k%2 else -1)*int(vals[0]),k)
            assert S==int(j)
            c+=1
    for q in (3,5,7,11):
        d=q*q
        F=fmpz_poly([int(k%q==0) for k in range(d-q+1)])
        A=fmpz_poly([R.randrange(-200,201) for _ in range(d*3+7)])
        B=fmpz_poly([R.randrange(-20,21) for _ in range(d+7)])
        assert fold_prime_power(A,d,q)==A%F
        assert F.resultant(A)==prime_square_normjet(A,B,q,2)[0]
    for d,T in ((3,3002),(27,210),(6561,711)):
        s=split_flags(d,T)
        assert all(bool(s[t])==isprime(2*d*t+1) for t in range(1,T+1))
    print("independent exact signed pencils",c,flush=True)


def main(T,independent=False):
    n=6561
    L,A=harmonic(n)
    d=3
    W=[]
    J=[]
    while d<=n:
        x,y=normjet(A,fmpz_poly([1]),d)
        assert x>0
        W.append(x)
        J.append(y)
        print("packet",d,"bits",x.bit_length(),y.bit_length(),flush=True)
        d*=3
    top=W[-1]
    assert W[-1].gcd(J[-1])==W[-1].gcd(prod(W[:-1]))==1
    if independent:
        assert (W[-1],J[-1])==normjet(A,fmpz_poly([1]),n,alternative_step)
    print("top and derivative sha256",digest(top),digest(J[-1]),flush=True)
    print("lower aggregate sha256",digest(prod(W[:-1])),flush=True)
    p0=45205291
    assert top%p0==0 and top%(p0*p0)!=0
    assert top%8==1 and (top//p0)%8==3
    assert J[-1]%p0==44208302 and prod(W[:-1])%p0==14416315
    t=monotonic()
    count,P=split_primorial(n,T)
    C=top.gcd(P)
    print("split range",2*n*T+1,"count",count,"gcd",C,
          "seconds",round(monotonic()-t,3),flush=True)
    assert C==p0 and (top//p0).gcd(P)==1
    if T in (50000,50000000):
        assert count=={50000:7757,50000000:5733790}[T]
    print("elapsed memory KiB",getrusage(RUSAGE_SELF).ru_maxrss,flush=True)
    return L,A,W,J

if __name__=="__main__":
    par=ArgumentParser()
    par.add_argument("--half-stride-bound",type=int,default=50000)
    par.add_argument("--independent",action="store_true")
    par.add_argument("--prime-squares",nargs="+",type=int)
    par.add_argument("--audit-squares",nargs="+",type=int)
    par.add_argument("--all-levels",action="store_true")
    par.add_argument("--angular-root",action="store_true")
    par.add_argument("--square-bound",type=int,default=1000000000)
    args=par.parse_args()
    if args.audit_squares:
        audit_squares(args.audit_squares)
    elif args.prime_squares:
        prime_square_controls(args.prime_squares,args.square_bound)
    else:
        quick_controls()
        _,A,W,J=main(args.half_stride_bound,args.independent)
        if args.all_levels:
            all_levels(W,J)
        if args.angular_root:
            angular_witness(A,W[-1],J[-1])
