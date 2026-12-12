"""Exact homogeneous seed and ramified inheritance controls."""
from functools import cache
from math import gcd, isqrt, prod
from resource import getrusage, RUSAGE_SELF
from time import monotonic

from flint import fmpz_mod_poly_ctx, nmod_poly


PCERT = {
    1111812113311181: (2,2,5,55590605665559),
    55590605665559: (2,436957489,63611),
    436957489: (2,2,2,2,3,3,11,311,887),
    412670427844921037470771: (2,3,5,7,7,13,29,37,113,281,797,14503,54833),
}


@cache
def prime(p):
    if p not in PCERT:
        assert 2 <= p < 10**11
        return all(p%d for d in range(2,isqrt(p)+1))
    f=PCERT[p]
    assert prod(f)==p-1 and all(prime(t) for t in f)
    return any(pow(b,p-1,p)==1 and all(gcd(pow(b,(p-1)//t,p)-1,p)==1
          for t in set(f)) for b in range(2,100))


def symbol(v,p):
    assert v%p
    z=pow(v,(p-1)//2,p)
    assert z in (1,p-1)
    return -1 if z==p-1 else 1


def tame(m,p,constant=0):
    assert p>m and prime(p)
    C=fmpz_mod_poly_ctx(p)
    X=C([0,1])
    H=C([constant]+[pow(j,-1,p) for j in range(1,m+1)])
    G=(X**m-1)//(X-1)
    return int(G.resultant(H)),int(H(1))


def band(n,p):
    P=1
    while P*p<=n:
        P*=p
    return n//P


def q3(n):
    M=1<<(n.bit_length()-1)
    return 3*M<2*n and 4*n<7*M


def direct_ramification(m,p,e):
    n=m*p**e
    v,h=tame(m,p)
    Q=nmod_poly([1]*n,p)
    for constant in (0,1):
        P=p**e
        coeff=[P*constant%p]
        for j in range(1,n+1):
            r,s=j,P
            while r%p==0:
                r//=p
                s//=p
            coeff.append(s*pow(r,-1,p)%p)
        actual=int(Q.resultant(nmod_poly(coeff,p)))
        expected=v*pow(h,P-1,p)%p
        assert actual==expected
    return v,h,actual


def q953_seed():
    tick=monotonic()
    q,p=953,8316278261
    n=q*q
    assert prime(p) and p>n and p%q==1
    V=[pow(j,-1,p) for j in range(1,n+1)]
    A=nmod_poly([V[-1]]+V[:-1],p)
    sumh=sum(V)%p
    assert sumh==7983876279
    def mul(a,b):
        c=a*b
        return nmod_poly([(int(c[i])+int(c[i+n]))%p for i in range(n)],p)
    def shift(a,k):
        s=1+q*k
        return nmod_poly([int(a[j*s%n]) for j in range(n)],p)
    def orbit(k):
        if k==1:
            return A
        a=orbit(k//2)
        z=mul(a,shift(a,k//2))
        return mul(z,shift(A,k-1)) if k%2 else z
    O=orbit(q)
    for j in range(1,q):
        assert all(O[j]==O[i*q+j] for i in range(q))
    U=nmod_poly([int(O[i*q])-int(O[n-q]) for i in range(q-1)],p)
    L=nmod_poly([sum(int(A[i*q+j]) for i in range(q)) for j in range(q)],p)
    G=nmod_poly([1]*q,p)
    u,l=int(G.resultant(U)),int(G.resultant(L))
    assert (l,u,l*u%p)==(7976571599,5939838470,3894221499)
    assert (symbol(l,p),symbol(u,p),symbol(l*u%p,p))==(1,-1,-1)
    y=next(z for k in range(2,30) if (z:=pow(k,(p-1)//q,p))!=1)
    X=nmod_poly([0,1],p)
    for r in (y,pow(y,-1,p)):
        B=X**q-r
        assert int(B.resultant(A%B))==int(U(r))
        assert int(A(r))==int(L(r))
    assert q3(n*p*p) and n*p*p==62812174117038020849349289
    print("953² homogeneous packet residues",l,u,"identity",sumh,
          "elapsed",round(monotonic()-tick,2),
          "RSS KiB",getrusage(RUSAGE_SELF).ru_maxrss,flush=True)


def reference_window_controls():
    for m,r,p,s,n in ((25,31,1531,1,58599025),(1,11,7103,3,50452609)):
        assert prime(r) and prime(p) and p>r>m and gcd(s,r-1)==1
        assert p%(r-1)==s and n==m*p*p and q3(n)
        assert all(band(n,j)==1 for j in (2,3,5,7))
        assert band(n,r)==2
        want=3*(pow(2,m*s*s,r)+1)%r
        actual=3*(pow(2,n,r)+1)%r
        assert actual==want and symbol(actual,r)==-1
        # Independently check the closed band-2 scalar for a small
        # exponent with the same class modulo r-1.
        nn=m*s*s
        X=nmod_poly([0,1],r)
        H=X+pow(2,-1,r)*X**2
        Q=(X**nn-1)//(X-1)
        v=int(Q.resultant(H))
        assert symbol(v,r)==-1
    print("fixed-reference-window band-2 examples, including prime square 7103²",flush=True)


def controls():
    for m,p,e in ((3,5,2),(3,11,2),(5,7,2),(9,11,2),(9,13,2)):
        v,h,g=direct_ramification(m,p,e)
        if (m,p)==(3,11):
            assert h==g==0
        assert g==(v if h else 0)
    p=1111812113311181
    r,h=tame(25,p)
    assert symbol(r,p)==-1 and h
    n=25*p*p
    assert q3(n) and n==30903154382636859484193490369025
    assert all(band(n,t)==1 for t in (2,3,5,7,11,13))
    print("explicit band-1 avoidance through 13",n, "H seed",r,h,flush=True)
    m,p=113**2,412670427844921037470771
    v,h=tame(m,p,0)
    original,_=tame(m,p,1)
    assert (v,original)==(189630490978512265392177,280285851654349847595032)
    assert h!=0 and (symbol(v,p),symbol(original,p))==(-1,1)
    assert not any(q3(m*p**(2*a)) for a in range(1,9))
    assert q3(m*p**18)
    print("113² affine-positive but homogeneous-negative at the auxiliary prime;",
          "identity",h,flush=True)


if __name__=="__main__":
    controls()
    reference_window_controls()
    q953_seed()
