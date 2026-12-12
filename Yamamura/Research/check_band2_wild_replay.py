"""Independent exact resultant and explicit ramified-layer controls."""
from math import lcm
from flint import fmpz_poly
from check_band2_zero_digit import angular_order, band, compressed, local_full, local_unit, teich, vp


def residue_polynomial(F,m):
    return fmpz_poly([int(a)%m for a in F.coeffs()])


def wild_rows(n,p,k,j,shift=0):
    a,P,b=band(n,p)
    m=p**k
    z=teich(-2,p,k)
    D=p**j
    c=[0]*D
    c[0]=(P+shift)%m
    for r in range(min(a,k-1)+1):
        t=P//p**r
        for h in range(1,n//t+1):
            if h%p:
                w=t*h%D
                c[w]=(c[w]+p**r*pow(z,h,m)*pow(h,-1,m))%m
    return c


def wild(n,p,k,j,shift=0):
    c=wild_rows(n,p,k,j,shift)
    m=p**k
    x=fmpz_poly([1,1])
    e=(p-1)*p**(j-1)
    P=fmpz_poly()
    y=x**p**(j-1)
    for _ in range(p):
        P=P*y+1
    assert P.degree()==e and P[0]==p
    assert all(P[i]%p==0 for i in range(e))
    P0=residue_polynomial(P,m)
    R=fmpz_poly()
    for t in reversed(c):
        R=residue_polynomial((R*x+t)%P0,m)
    terms=[]
    for i,t in enumerate(R.coeffs()):
        if t:
            d,u=vp(int(t),p)
            terms.append((e*d+i,u%p))
    assert terms
    depth,u=min(terms)
    assert depth% e==0
    return depth//e,u


def actual_wild_controls():
    for s,p,d,u in [(55,11,None,None),(2565,19,1,17),(10659,19,2,8)]:
        n=s*s
        v,_=vp(n,p)
        a,P,b=band(n,p)
        assert b==2 and pow(-2,n,p)==1
        w=compressed(n,p,5)
        e,t=vp(w,p)
        if d is None:
            d,u=e,t%p
        assert (d,u)==(e,t%p) and d<=a-v+2
        for j in range(1,v+1):
            assert wild(n,p,d+1,j)==(d,u)
        print("explicit wild layers actual",n,p,v,"root depth and unit",d,u,flush=True)
    # Force the edge case by changing only the constant of the normalized
    # p-adic polynomial (this is not an actual constant-one claim).
    n,p=55**2,11
    a,P,b=band(n,p)
    v,_=vp(n,p)
    d=a-v+2
    shift=(p**d-compressed(n,p,d+1))%p**(d+1)
    for j in range(1,v+1):
        assert wild(n,p,d+1,j,shift)==(d,1)
    print("synthetic only: both ramified layers at their uniform-depth edge",d,flush=True)

def wild_norm(n,p,k,j,shift=0):
    c=wild_rows(n,p,k,j,shift)
    q=p**(j-1)
    F=fmpz_poly([int(i%q==0) for i in range((p-1)*q+1)])
    D=F.resultant(fmpz_poly(c))
    return vp(int(D),p)


def synthetic_deep_controls():
    # Deliberate constant deformations of the normalized polynomial.
    # At p=11 the angular order is one, at p=179 it is three.
    for n,p,want in [(55**2,11,1),(179*445,179,3)]:
        a,P,b=band(n,p)
        v,_=vp(n,p)
        assert b==2 and pow(-2,n,p)==1 and angular_order(p)==want
        d=a+v+1
        q=p**(d+1)
        shift=(p**d-compressed(n,p,d+1))%q
        for k in range(1,v+1):
            W=a+v-2*k+2
            assert d>W
            e=(p-1)*p**(k-1)
            v0,u=wild_norm(n,p,d+1,k,shift)
            assert (v0,u%p)==(e*W+p**(k-1)*want,1)
        print("synthetic only: explicit deep wild layer norms",n,p,v,want,flush=True)


def direct_small():
    n,p=25,11
    a,P,b=band(n,p)
    L=lcm(*range(1,n+1))
    A=fmpz_poly([L]+[L//j for j in range(1,n+1)])
    W=int(fmpz_poly([1]*n).resultant(A))
    e,u=vp(W,p)
    d=compressed(n,p,2)//p
    assert e==1 and n*u*pow(L//P,-(n-1),p)%p==local_unit(n,p,d)==7
    print("exact full polynomial n=25,p=11: normalized valuation and unit",e,7,flush=True)


if __name__=="__main__":
    direct_small()
    actual_wild_controls()
    synthetic_deep_controls()
