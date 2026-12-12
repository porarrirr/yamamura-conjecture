#!/usr/bin/env python3
"""Independent residue-degree-two checks for the half-turn anti-trace."""
from flint import nmod_poly, fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx


def leading(n,p):
    e,P=0,1
    while P*p<=n:
        e,P=e+1,P*p
    H=nmod_poly([0]+[pow(j,-1,p) for j in range(1,n//P+1)],p)
    return H,e,P


def resultant(A,B):
    a,b=A.degree(),B.degree()
    assert a>=0 and b>=0
    if b==0:
        return B[0]**a
    C=A%B
    assert C.degree()>=0
    v=B[b]**(a-C.degree())*resultant(B,C)
    return -v if a*b%2 else v


def regular(R,H,N,z,cut):
    T=R([0,1])
    Q,r=divmod(T.pow_mod(N,H*cut)-z,cut)
    assert r.is_zero()
    extra=N-cut.degree()-Q.degree()
    out=H[H.degree()]**extra*resultant(Q,H)
    return -out if H.degree()*extra%2 else out


def lift_digit(n,p,P,g):
    mod=p*p
    gg=nmod_poly([int(x) for x in g],mod)
    X=nmod_poly([0,1],mod)
    root=X.pow_mod(p**g.degree(),gg)
    assert (root.pow_mod(n,gg)-1).is_zero()
    res=nmod_poly([],mod)
    for j in range(1,n//(P//p)+1):
        c=pow(j//p,-1,mod) if j%p==0 else p*pow(j,-1,mod)
        res=(res+c*root.pow_mod(j*(P//p),gg))%gg
    assert all(int(x)%p==0 for x in res)
    result=[int(x)//p for x in res]
    assert any(result)
    return result


def char(a,p):
    r=pow(a%p,(p-1)//2,p)
    assert r in (1,p-1)
    return 1 if r==1 else -1


def check_inert_case(a,expected):
    n=5**a
    M=1<<(n.bit_length()-1)
    assert 6*M<4*n<7*M
    p=19
    H,e,P=leading(n,p)
    X=nmod_poly([0,1],p)
    g=X**2+15*X+1
    assert H.gcd(X.pow_mod(n,H)-1)==g
    assert (X.pow_mod(5,g)-1).is_zero() and not (X%g-1).is_zero()
    K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)([1,15,1]),var='z')
    R=fq_default_poly_ctx(K)
    z=K.gen()
    Y=R([0,1])
    assert z**p==z**-1
    h=R([K(int(c)) for c in H])
    digit=lift_digit(n,p,P,g)
    values=[]
    for row,lam in enumerate((z,z*z)):
        A=K(1)
        for j in range(1,a+1):
            cut=Y-z if j==1 and row==0 else R([1])
            A*=regular(R,h,5**(j-1),lam,cut)
        # The leading harmonic polynomial is h(X^(p^e)); Frobenius
        # permutes the labels, so it acts on the regular product.
        if e%2:
            A=A**p
        if row==0:
            A*=K(digit)
        values.append(A)
    c0,c1=values
    u0,u1=c0-c0**p,c1-c1**p
    assert not u0.is_zero() and not u1.is_zero()
    D=int((c0*c1).norm())
    # Independent rational regular product: do not split into quartic labels.
    cut=(X-1)*g
    quotient,remainder=divmod(X.pow_mod(n,H*cut)-1,cut)
    assert remainder.is_zero()
    extra=n-cut.degree()-quotient.degree()
    unit=(int(quotient.resultant(H))*pow(int(H.leading_coefficient()),extra,p)
          *pow(-1,H.degree()*extra,p))%p
    assert unit
    assert int(g.resultant(nmod_poly(digit,p)))*unit%p==D
    t=1+2*(z+z**-1)
    assert t*t==K(5)
    Runit=int(t*u0*u1)
    a0,a1,dig,Dwant,Rwant,swant=expected
    assert (c0,c1)==(K(a0),K(a1))
    assert (digit,D,Runit,char(D,p))==(dig,Dwant,Rwant,swant)
    # v_p(D)=2 and v_p(R)=1, so the latter character is the symbol.
    print(a,p,e,n//(P//p),c0,c1,D,Runit,char(D,p),flush=True)


def verify_period():
    from math import lcm
    B=19*lcm(*(19**j-1 for j in range(1,6)))
    J=81900
    assert B==129773187575280 and B%25!=0
    assert pow(5,J,B//5)==1
    assert all(pow(5,J//r,B//5)!=1 for r in (2,3,5,7,13))
    assert J==2**2*3**2*5**2*7*13
    assert 360*J==29484000


if __name__=='__main__':
    verify_period()
    check_inert_case(142,([3,14],[7,8],[14,2],16,12,1))
    check_inert_case(164,([16,5],[14,3],[18,13],11,5,1))
    check_inert_case(378,([13,10],[0,9],[17,12],12,11,-1))
