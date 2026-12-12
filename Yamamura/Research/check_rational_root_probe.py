"""Unfactored rational-root character with exact CRT denominator handling."""
from argparse import ArgumentParser
from math import gcd, lcm
from resource import getrusage, RUSAGE_SELF
from time import monotonic

from flint import fmpz, fmpz_poly, fmpz_mod_poly_ctx, nmod_poly
from sympy import isprime, primerange


def input_data(q,r):
    n=q*q
    N=(r**q-1)//(r-1)
    assert N%2==1 and gcd(r-1,N)==1 and pow(r,q,N)==1
    assert N%q!=0
    V=N
    small=[]
    for p in primerange(q+1,n+1):
        if p%q!=1 or V%p:
            continue
        P,M=p,1
        while P*p<=n:
            P*=p
        while V%p==0:
            V//=p; M*=p
        small.append((p,M,P))
    def idem(m):
        return (N//m)*pow(N//m,-1,m)
    bits=[(p,M,P,idem(M)) for p,M,P in small]
    e=idem(V)
    def coefficient(j):
        x=e*(pow(j,-1,V) if j else 1)
        for p,M,P,b in bits:
            if j:
                d,k=j,P
                while d%p==0:
                    d//=p; k//=p
                assert k
                x+=b*k*pow(d,-1,M)
            else:
                x+=b*P
        return x%N
    F=[coefficient(j) for j in range(n+1)]
    F[0]=(F[0]+F.pop())%N
    for p,M,P,_ in bits:
        # Independent leading-digit formula identifies the normalization.
        H={j*P:pow(j,-1,p) for j in range(1,n//P+1)}
        for j,z in enumerate(F):
            assert z%p==(H.get(j,0)+(H.get(n,0) if j==0 else 0))%p
    print("CRT-normalized denominator primes",small,flush=True)
    return N,small,fmpz_poly(F)


def cyclic(q,N,A,mark):
    n=q*q
    N=fmpz(N)
    muls=0
    def mul(a,b):
        nonlocal muls
        z=a*b
        out=fmpz_poly([(z[i]+z[i+n])%N for i in range(n)])
        muls+=1
        mark("cyclic product",muls)
        return out
    def shift(a,k):
        s=1+q*k
        return fmpz_poly([a[j*s%n] for j in range(n)])
    def orbit(k):
        if k==1:
            return A
        z=orbit(k//2)
        w=mul(z,shift(z,k//2))
        return mul(w,shift(A,k-1)) if k%2 else w
    B=orbit(q)
    for j in range(1,q):
        assert all(B[j+i*q]==B[j] for i in range(q))
    c=B[n-q]
    U=fmpz_poly([(B[i*q]-c)%N for i in range(q-1)])
    L=fmpz_poly([sum((A[i*q+j] for i in range(q)),fmpz(0))%N for j in range(q)])
    return L,U


def direct_binomial(q,N,r,A,L,U,mark):
    C=fmpz_mod_poly_ctx(N)
    X=C([0,1]); g=X**q-r
    src=C(list(A))
    B=src%g
    def shift(B,k):
        z=pow(r,k,N)
        return C([int(x)*pow(z,j,N)%N for j,x in enumerate(B)])
    def orbit(k):
        if k==1:
            return B
        x=orbit(k//2)
        y=x*shift(x,k//2)%g
        return y*shift(B,k-1)%g if k%2 else y
    v=orbit(q)
    assert v.degree()<=0 and v[0]==C(list(U))(r)
    assert src(r)==C(list(L))(r)
    mark("direct binomial cross-check at the auxiliary root")


def signed_low(q,N):
    n=q*q
    count=0
    odd=[]
    for p in primerange(3,n//2+1):
        if p==q or fmpz(p).jacobi(fmpz(N))!=-1:
            continue
        P=p
        while P*p<=n:
            P*=p
        b=n//P
        if b<=1:
            continue
        X=nmod_poly([0,1],p)
        H=nmod_poly([pow(j,-1,p) for j in range(1,b+1)],p)
        G=H.gcd(X.pow_mod(n,H)-1)
        if G(1)==0:
            G//=X-1
        if G.degree():
            ds=[h.degree() for h,e in G.factor()[1]]
            if any(d%2 for d in ds):
                odd.append((p,ds))
        count+=1
    return count,odd


def completeness_control():
    q,p=7,53
    W=2*3**2*p*59**2
    C=8*lcm(*range(1,q*q+1))*59
    def phi(r):
        return sum(r**j for j in range(q))
    j=next(j for j in range(p) if fmpz(phi(j)).jacobi(fmpz(p))==-1)
    r=C*((j*pow(C,-1,p))%p)
    N=phi(r)
    assert r>1 and r%p==j and N%8==1
    assert gcd(W,N)==1 and fmpz(W).jacobi(fmpz(N))==-1
    assert fmpz(W//p).jacobi(fmpz(N))==1
    print("CRT hidden-large-prime completeness control",flush=True)


def composite_degree_control():
    q,n,r=5,225,3
    P,N,prime=121,121,11
    assert pow(r,q,N)==1 and gcd(r-1,N)==1
    def normalized(j):
        dj,k=j,P
        while dj%prime==0:
            dj//=prime
            k//=prime
        assert k
        return k*pow(dj,-1,N)%N
    A=fmpz_poly([P%N]+[normalized(j) for j in range(1,n+1)])
    X=fmpz_poly([0,1])
    G=fmpz_poly([1]*n)
    result=fmpz_poly([1]*(n//q)).resultant(A)%N
    product=fmpz_poly([1]*(n//q))
    for i in range(1,q):
        f=X**(n//q)-pow(r,i,N)
        result=result*(f.resultant(A)%N)%N
        product*=f
    assert all((product[j]-G[j])%N==0 for j in range(n))
    assert result==G.resultant(A)%N
    print("composite degree 225, complete row modulo 11^2:",result,flush=True)


def run(q,r):
    assert q>3 and isprime(q) and r>1 and r%q!=1
    start=monotonic()
    def mark(*a):
        print(*a,"elapsed",round(monotonic()-start,2),
              "rss KiB",getrusage(RUSAGE_SELF).ru_maxrss,flush=True)
    N,small,A=input_data(q,r)
    L,U=cyclic(q,N,A,mark)
    direct_binomial(q,N,r,A,L,U,mark)
    C=fmpz_mod_poly_ctx(N)
    roots=[pow(r,i,N) for i in range(1,q)]
    norms=[]
    for v in [L,U]:
        row=C(list(v))
        prod=fmpz(1)
        for x in roots:
            prod=prod*fmpz(int(row(x)))%N
        assert prod.gcd(fmpz(N))==1
        norms.append(prod)
    signs=[z.jacobi(fmpz(N)) for z in norms]
    old=[]
    if q==113:
        old=[p for p in (227,8878411)]
        assert all(gcd(p,N)==1 for p in old)
        for p in old:
            signs[0]*=fmpz(p).jacobi(fmpz(N))
    expected={(113,2):[-1,-1],(113,5):[1,-1],(953,2):[1,-1]}
    if (q,r) in expected:
        assert signs==expected[q,r]
    count,odd=signed_low(q,N)
    assert odd==([(227,[1])] if q==113 and r==2 else
                 [(1907,[1,1])] if q==953 and r==2 else []),(count,odd)
    mark("residual scalar signs",signs,"eligible lows",count,
         "odd-degree exceptions at known contact sites",odd)
    return signs


if __name__=="__main__":
    p=ArgumentParser()
    p.add_argument('--q',type=int,choices=(113,953),default=113)
    p.add_argument('--r',type=int,nargs='+',default=[2,5])
    a=p.parse_args()
    completeness_control()
    composite_degree_control()
    for r in a.r:
        assert (a.q,r) in ((113,2),(113,5),(953,2))
        run(a.q,r)
