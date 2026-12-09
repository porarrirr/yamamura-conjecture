#!/usr/bin/env python3
"""Factor- and valuation-complete cubic/quintic leading-band certificates."""
from flint import nmod_poly, fmpz_mod_poly_ctx

# p, leading digit, g in F_p, lifted g modulo p², order, prime divisors, square-root example
DATA=(
    (13,4,[4,2,10,1],[147,132,88,1],549,(3,61),1281),
    (11,6,[6,3,2,7,10,1],[94,3,46,29,120,1],80525,(5,3221),1336715),
)


def scalar(j,p):
    if j%p==0:
        return pow(j//p,-1,p*p)
    return p*pow(j,-1,p*p)%(p*p)


def check(p,D,g_data,G_data,d,primes,s):
    m=p*p
    g=nmod_poly(g_data,p); x=nmod_poly([0,1],p)
    h=nmod_poly([0]+[pow(j,-1,p) for j in range(1,D+1)],p)
    assert h==pow(D,-1,p)*x*g
    f=g.degree()
    assert f in (3,5) and d%2==1
    assert all(g(r)!=0 for r in range(p))
    assert pow(x,p**f,g)==x # f prime; no degree-one factor, hence irreducible
    assert pow(x,d,g)==1
    for l in primes:
        assert d%l==0 and pow(x,d//l,g)!=1
    U=fmpz_mod_poly_ctx(m); X=U([0,1]); G=U(G_data)
    assert nmod_poly([int(v) for v in G.coeffs()],p)==g
    assert pow(X,d,G)==1
    value=U([])
    for j in range(1,p*(D+1)):
        value=(value+scalar(j,p)*pow(X,j,G))%G
        if j>=p*D:
            assert all(int(c)%p==0 for c in value.coeffs()) and not value.is_zero()
    n=s*s
    a=0
    while p**(a+1)<=n:
        a+=1
    binary=1<<(n.bit_length()-1)
    assert 6*binary<=4*n<7*binary and s%2==1
    assert n%p!=0 and n%d==0 and n//p**a==D and a>=2
    # Independently evaluate every nonvanishing normalized term at the
    # example, with actual degree indices and Frobenius exponent.
    u=p**(a-1)
    exact=U([])
    for i in range(u,n+1,u):
        j=i//u
        exact=(exact+scalar(j,p)*pow(X,i,G))%G
    assert all(int(c)%p==0 for c in exact.coeffs()) and not exact.is_zero()
    print("tame band",p,"digit",D,"selected order",d,"orbit degree",f,
          "all cutoffs",p*D,p*(D+1)-1,"norm valuation",f,
          "actual odd-square Q3",n,flush=True)


if __name__=="__main__":
    for row in DATA:
        check(*row)
