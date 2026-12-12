#!/usr/bin/env python3
"""Mixed Frobenius Hasse signs at the actual #756 anchors and a new return."""
from math import gcd
from flint import fmpz_mod_poly_ctx,nmod_poly

P,L,D=59,47,145
N0=15532131605**2
M=227985784010710
R=8663459792406981
N1=N0*R**2


def lg(n,p):
    k,q=0,1
    while q*p<=n:
        k+=1;q*=p
    return k,q


def chi(a,p):
    y=pow(int(a)%p,(p-1)//2,p)
    assert y in (1,p-1)
    return 1 if y==1 else -1


def q3(n):
    q=1<<(n.bit_length()-1)
    return 6*q<4*n<7*q


def toys():
    p=P; X=nmod_poly([0,1],p)
    f=nmod_poly([17,20,1],p)
    H=nmod_poly([0]+[pow(i,-1,p) for i in range(1,9)],p)
    period_modulus=(H//X)*(X-1)*f
    assert X.pow_mod(M,period_modulus)==1
    assert M%(p-1)==M%(L-1)==M%L==M%p==M%D==0
    assert R%M==1 and gcd(R*N0,p*L)==1
    assert all(X.pow_mod(D//q,f)!=1 for q in (5,29))
    assert X.pow_mod(D,f)==1
    a=X.pow_mod(30,f); b=X.pow_mod(116,f)
    assert a==28 and a*b%f==X
    assert a.pow_mod(p,f)==a and b.pow_mod(p+1,f)==1
    A=(a+a.pow_mod(28,f))%f
    B=(b+b.pow_mod(4,f))%f
    assert (A,B,A-B)==(47,33,14)
    assert (1-X)*(1-X.pow_mod(p,f))%f==38
    assert 28*14%p==38 and chi(28,p)==1 and chi(14,p)==chi(38,p)==-1


def actual_contact(n):
    """Complete mod-p grid and angle; normalized arithmetic adapted from #756."""
    p=P; a,pa=lg(n,p)
    assert n%p!=0 and n%D==0 and q3(n) and n//pa==8
    H=nmod_poly([0]+[pow(k,-1,p) for k in range(1,9)],p)
    X=nmod_poly([0,1],p); g=nmod_poly([17,20,1],p)
    assert H.gcd(X.pow_mod(n,H)-1)==g
    w0,r=divmod(X.pow_mod(n,H*(X-1)*g)-1,(X-1)*g)
    assert not r

    def power_sum(k,F):
        if k==0:return nmod_poly([1],p),nmod_poly([],p)
        x,y=power_sum(k//2,F)
        q=x*x%F; v=y*(1+x)%F
        return (q*X%F,(v+q)%F) if k%2 else (q,v)
    _,s=power_sum(n,H*g)
    w1,r1=divmod(s,g)
    assert not r1 and w1==w0
    rdeg=n-3
    regular=int(H.resultant(w0))*pow(int(H.leading_coefficient()),rdeg-w0.degree(),p)*(-1)**(H.degree()*rdeg)%p

    C=fmpz_mod_poly_ctx(p*p); F=C([17,20,1]); X=C([0,1])
    lift=X.pow_mod(p*pow(p,-1,D),F)
    assert lift==C([1947,1122]) and lift.pow_mod(D,F)==1
    y=lift.pow_mod(pa//p,F)
    A=C([0]); pow_y=C([1])
    for k in range(1,n//(pa//p)+1):
        pow_y=pow_y*y%F
        a_k=pow(k//p,-1,p*p) if k%p==0 else p*pow(k,-1,p*p)
        A=(A+a_k*pow_y)%F
    digits=tuple(int(A[i])//p for i in range(2))
    assert A==C([p*d for d in digits]) and any(digits)
    sing=int(g.resultant(nmod_poly(list(digits),p)))
    u,v=digits
    assert sing==(u*u-20*u*v+17*v*v)%p
    determinant=regular*sing%p

    def traced(A):
        return (2*int(A[0])-20*int(A[1]))%p
    X=nmod_poly([0,1],p)
    def hasse_on_depth_one(T):
        d=(traced(T)*traced(T*X*X%g)-traced(T*X%g)**2)%p
        return chi(-1,p)*chi(d,p)
    normed=nmod_poly(list(digits),p)
    u_sign=hasse_on_depth_one(normed)
    v_sign=hasse_on_depth_one(normed*(1-X)%g)
    assert u_sign==chi(sing,p) and v_sign==-u_sign
    print(n,"degree=two; depth=one; singular/regular/full",
          sing,regular,determinant,"square",chi(determinant,p),
          "Hasse",u_sign,v_sign)
    return digits,(sing,regular,determinant),(u_sign,v_sign)


if __name__=="__main__":
    toys()
    assert N1==18106931211636976747824965246223957254907653617595025
    assert lg(N0,P)[0]==11 and lg(N1,P)[0]==29
    assert N0//P**10==N1//P**28==472
    for n in (N0,N1):
        a,q=lg(n,L)
        assert n%L and n//q==2
        seed=(pow(2,n,L)+1)*pow(3,-1,L)%L
        assert seed==33 and chi(seed,L)==-1
        assert actual_contact(n)==((42,15),(10,40,46),(-1,1))
    assert actual_contact(1305**2)==((29,50),(4,31,6),(1,-1))
