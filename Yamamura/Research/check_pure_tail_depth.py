"""Exact relative products and valuation checks in ramified cyclotomic towers."""
from fractions import Fraction
from flint import fmpz_mod_poly_ctx, fmpz_poly
from sympy import primerange


def vp(n,q):
    if not n:
        return None
    v=0
    while n%q==0:
        n//=q
        v+=1
    return v


def moment(q,i,j,k=2):
    M=q**k
    return sum(pow(a,-i,M)*pow(q-a,-j,M) for a in range(1,q))%M


def conductor(ctx,q,m):
    L=q**(m-1)
    return ctx([int(j%L==0) for j in range((q-1)*L+1)])


def vals(poly,ctx,q,m,phi):
    """Expand in the Eisenstein uniformizer X-1; no cancellation of minimum weights."""
    L=(q-1)*q**(m-1)
    shifted=poly.compose(ctx([1,1]))
    assert shifted.degree()<L
    terms=[Fraction(v,L) for j,c in enumerate(shifted.coeffs())
           if c for v in [vp(int(c),q)*L+j]]
    assert terms
    return min(terms)


def check(q,m):
    n=q**m
    precision=5*m+5
    M=q**precision
    C=fmpz_mod_poly_ctx(M)
    X=C([0,1])
    H=conductor(C,q,m)
    U=C([0]+[pow(j,-1,M) if j%q else 0 for j in range(1,n)])%H
    arr=[n]
    for j in range(1,n+1):
        a=j
        c=n
        while a%q==0:
            a//=q
            c//=q
        arr.append(c*pow(a,-1,M)%M)
    A=C(arr)%H
    B=(A-n*U)%H
    D=n-n//q
    lower=(q-1)*q**(m-2)
    vu=vals(U,C,q,m,H)
    expected=Fraction(m)-Fraction(q if q==3 else q-2,D)
    assert vu==expected,(q,m,vu,expected)
    V=C([1])
    mult=n//q
    for a in range(q):
        V=V*A.compose_mod(X.pow_mod(1+a*mult,H),H)%H
    delta=(V-B.pow_mod(q,H))%H
    v=vals(delta,C,q,m,H)
    c=moment(q,2,2,precision)
    r=vp(c,q)
    assert r is not None
    E=(delta*(X**q-1)**2+
       B.pow_mod(q-2,H)*X**q*(q**(4*m+1)*c*pow(2,-1,M)%M))%H
    guard=(Fraction(4*m+2)-Fraction(1,lower) if q<7 else
           Fraction(4*m+3)-Fraction(2,lower) if q==7 else
           Fraction(4*m+4)-Fraction(3,lower))
    assert not E or vals(E,C,q,m,H)>=guard,(q,m,E,guard)
    expected=Fraction(4*m+1+r)-Fraction(2,lower)
    if r+4*m+1<guard:
        assert v==expected,(q,m,v,expected)
    else:
        assert v>=guard-Fraction(2,lower), (q,m,v,guard)
    lowphi=fmpz_poly([int(j%q**(m-2)==0) for j in range(lower+1)])
    def absolute(poly):
        assert all(not a or j%q==0 for j,a in enumerate(poly.coeffs()))
        return int(lowphi.resultant(fmpz_poly([int(poly[j]) for j in range(0,D,q)])))%M
    vabs=vp((absolute(V)-pow(absolute(B),q,M))%M,q)
    a_min=(5*m if q>=7 else (8 if (q,m)==(3,2) else 5*m-1))
    assert vabs is None or vabs>=a_min, (q,m,vabs,a_min)
    if m==2:
        assert vabs==4*m+1+r-(1 if q==3 else 0)
    print(q,m,n,vu,v,r,vabs,flush=True)


if __name__=="__main__":
    for q,m in ((3,2),(3,3),(3,4),(5,2),(5,3),(7,2),(7,3),(11,2),(13,2),(17,2),(19,2),(37,2)):
        check(q,m)
    print("exceptional samples",[int(q) for q in primerange(7,1200) if moment(q,2,2)==0])
