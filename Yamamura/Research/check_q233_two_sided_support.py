"""Two independent above-degree parity rows at q=233.
CRT/cyclic and binomial routines adapted from #736 (c3de74453fce802eaec22786896de098fe637cfe)."""
from math import gcd
from time import monotonic
from flint import fmpz, fmpz_poly, fmpz_mod_poly_ctx, nmod_poly
from sympy import isprime, primerange
from math import isqrt
from resource import getrusage, RUSAGE_SELF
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



def exact_low():
    q,p,z=233,467,256
    n=q*q
    assert all(p%d for d in range(2,isqrt(p)+1))
    X=nmod_poly([0,1],p)
    H=nmod_poly([0]+[pow(j,-1,p) for j in range(1,n//p+1)],p)
    G=H.gcd(X.pow_mod(n,H)-1)
    assert G==X-z and z!=1 and pow(z,q,p)==1
    pp=p*p
    y=pow(z,p,pp)
    assert y==5393 and pow(y,q,pp)==1
    coeffs=[p]+[p*pow(j,-1,p) if j%p else pow(j//p,-1,pp)
               for j in range(1,n+1)]
    v=0
    for c in reversed(coeffs):
        v=(v*y+c)%pp
    w=0
    power=1
    for c in coeffs:
        w=(w+power*c)%pp
        power=power*y%pp
    assert v==w==26*p
    print("lower-only explicit valuation 1:",p,z,y,v//p,flush=True)


def test_probe(r, expected, expected_count, expected_small):
    q=233
    assert isprime(q) and 6*(1<<15)<=4*q*q<7*(1<<15)
    N,small,A=input_data(q,r)
    assert small==expected_small
    L,U=cyclic(q,N,A,lambda *args:None)
    direct_binomial(q,N,r,A,L,U,lambda *args:None)
    C=fmpz_mod_poly_ctx(N)
    roots=[pow(r,i,N) for i in range(1,q)]
    signs=[]
    for row in (L,U):
        h=C(list(row))
        out=fmpz(1)
        for x in roots:
            out=out*fmpz(int(h(x)))%N
        assert out.gcd(fmpz(N))==1
        signs.append(out.jacobi(fmpz(N)))
    count,odd=signed_low(q,N)
    assert signs==expected and count==expected_count and not odd
    print("above-degree character",r,signs,"low screens",count,flush=True)


if __name__=="__main__":
    t=monotonic()
    exact_low()
    test_probe(6,[-1,1],1434,[])
    test_probe(8,[1,-1],1503,[(1399,1399,1399)])
    print("PASS",round(monotonic()-t,2),"s",getrusage(RUSAGE_SELF).ru_maxrss,"KiB")
