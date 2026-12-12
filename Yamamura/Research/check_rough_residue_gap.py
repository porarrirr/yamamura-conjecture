"""Exact checks for the rough-residue gap (FLINT 0.9 / SymPy 1.14)."""
from functools import cache
from math import gcd, isqrt, lcm, prod

from flint import fmpz_poly, nmod_poly
from sympy import n_order, primerange

Q = 12203587837428419486603
R = 1106629
T = 5513856874087169
CERT = {
    Q: (2, R, T),
    R: (2, 2, 3, 92219),
    T: (2,)*8 + (919, 23436891637),
    23436891637: (2, 2, 3, 1953074303),
}


@cache
def is_prime(p):
    if p not in CERT:
        return p >= 2 and all(p%d for d in range(2, isqrt(p)+1))
    fs = CERT[p]
    assert prod(fs) == p-1 and all(is_prime(r) for r in set(fs))
    return any(pow(a,p-1,p)==1
               and all(gcd(pow(a,(p-1)//r,p)-1,p)==1 for r in set(fs))
               for a in range(2,200))


def band(n,p):
    P = 1
    while P*p <= n:
        P *= p
    return n//P, P


def char(x,r):
    a = pow(x%r, (r-1)//2, r)
    assert a in (1,r-1)
    return 1 if a == 1 else -1


def range_fixture():
    q = Q
    n = q*q
    assert is_prime(q) and q-1==2*R*T and R<T and is_prime(R) and is_prime(T)
    dyad = 1<<(n.bit_length()-1)
    assert 3*dyad<2*n and 4*n<7*dyad
    base = lcm(28,10)
    assert q%base==3 and q%3==2 and q%11==10
    assert all(band(n,p)[0]==1 for p in (2,3,5,7))
    for r,want in [(29,(-1,1)),(11,(1,-1))]:
        assert is_prime(r) and band(n,r)[0]==2
        a,b = (pow(2,q,r)+1)%r, (pow(2,n,r)+1)%r
        actual = (a*pow(3,-1,r)%r, b*pow(a,-1,r)%r)
        assert tuple(char(z,r) for z in actual)==want
    exception = {(2,-1):193,(4,1):241,(6,-1):313,(6,1):337,(8,-1):353}
    for k in range(2,11,2):
        for e in [-1,1]:
            p = exception.get((k,e))
            if p is None:
                p = next(p for p in [3,11] if (k+e)%p==0)
            assert is_prime(p) and 1<p<k*n+e and (k*n+e)%p==0
    print("rank two degree", n, "minimum odd order factor", R,
          "no +/- split below 10*n; shared below-degree band needs", 2*R+2, flush=True)


def packet_gcd(q,p):
    n=q*q
    b,P=band(n,p)
    X=nmod_poly([0,1],p)
    H=nmod_poly([pow(j,-1,p) for j in range(1,b+1)],p)
    if b==1:
        G=nmod_poly([1],p)
    else:
        G=H.gcd(X.pow_mod(n,H)-1)
    if G.degree()==0:
        return 0,0,b,P
    L=G.gcd(X.pow_mod(q,G)-1)
    U=G//L
    if L(1)==0:
        L//=X-1
    return L.degree(), U.degree(), b, P


def valuation(z,p):
    a=0
    while z%p==0:
        a+=1
        z//=p
    return a


def check_digits():
    cases=odd_upper=joint=0
    for q in primerange(3,102):
        n=q*q
        # q itself also bounds the least possible odd nonsplit order at q^2.
        rho=next((r for r in primerange(3,q) if (q-1)%r==0),q)
        for p in primerange(2,min(n+1,400)):
            if p==q:
                continue
            L,U,b,P=packet_gcd(q,p)
            f,F=int(n_order(p,q)),int(n_order(p,n))
            assert b<p and b*b<n and L+U<=b-1
            assert F in (f,f*q) and L%f==0 and U%F==0
            if U:
                assert F==f>1
            if U and F%2:
                odd_upper+=1
                assert F>=rho and p>=rho+2 and P*(rho+1)<=n
                if L:
                    joint+=1
                    assert b>=2*F+2 and p>=2*rho+3 and P*(2*rho+2)<=n
            cases+=1
    print("actual leading gcd controls",cases,"odd-degree top contacts",odd_upper,"with lower",joint,flush=True)
    for q in [3,5,7,11,13]:
        n=q*q
        N=lcm(*range(1,n+1))
        A=fmpz_poly([N]+[N//j for j in range(1,n+1)])
        L=abs(int(fmpz_poly([1]*q).resultant(A)))
        U=abs(int(fmpz_poly([int(i%q==0) for i in range(n-q+1)]).resultant(A)))
        assert L%q and U%q
        for p in primerange(2,n):
            if p==q:continue
            a,b=valuation(L,p),valuation(U,p)
            f,F=int(n_order(p,q)),int(n_order(p,n))
            assert a%f==0 and b%F==0
            if a and b and a%2 and b%2:
                assert band(n,p)[0]>=2*f+2
        print("complete integer resultant parity replay",q,n,L.bit_length(),U.bit_length(),flush=True)


if __name__=="__main__":
    range_fixture()
    check_digits()
