#!/usr/bin/env python3
"""An aligned fixed-coefficient collision and its relative character words."""
from math import gcd, lcm
from flint import nmod_poly

q,p,E,b,t=37,5477,57634,293,1979
alpha,beta=375,3695
n=q**E


def top(n,p):
    lo,hi=0,1
    while p**hi<=n:
        hi*=2
    while hi-lo>1:
        k=(hi+lo)//2
        if p**k<=n: lo=k
        else: hi=k
    return p**lo,lo


def harmonic(p,b):
    return nmod_poly([0]+[pow(j,-1,p) for j in range(1,b+1)],p)


def regular(p,b,contacts):
    X=nmod_poly([0,1],p)
    H=harmonic(p,b)
    c=int(H.leading_coefficient())
    B=H*pow(c,-1,p)
    J=nmod_poly([1],p)
    for x in contacts:
        J*=X-x
    K=(X-1)*J*B
    M=p*lcm(*(p**h.degree()-1 for h,e in H.factor()[1] if h!=X))
    assert X.pow_mod(M,K//X)==1
    E0=n%M+M
    assert H.gcd(X.pow_mod(E0,H)-1)==J
    V,rem=divmod(X.pow_mod(E0,K)-1,(X-1)*J)
    assert not rem
    return int(B.resultant(V))*pow(c,E0-1-J.degree(),p)%p


def series(k,r,m):
    v=1
    u=0
    for j in range(1,k+1):
        v=v*r%m
        u=(u+v*pow(j,-1,m))%m
    return u


def angle(p,b,t,r):
    w=pow(r,p,p*p)
    R=sum(pow(r,j,p) for j in range(b))%p
    v=(series(b,w,p*p)+p*(R*series(p-1,r,p)+pow(r,b,p)*series(t,r,p)))%(p*p)
    assert v%p==0
    return v//p


def bit(u,p):
    u%=p
    assert u
    return int(pow(u,(p-1)//2,p)==p-1)


def word(r,e,p):
    return bit((1-pow(r,e,p))*pow(1-r,-1,p),p)


def finite_fibres():
    checks=0
    for q,j,p in ((3,3,109),(5,3,251),(7,2,197)):
        D=q**j
        z=next(x for x in range(2,p) if pow(x,D,p)==1 and pow(x,D//q,p)!=1)
        Q=q**(j-1)
        alpha=pow(z,Q,p)
        for a in range(1,q):
            coeff=[(1-pow(z,a+k*q,p))*pow(1-z,-1,p)%p for k in range(Q)]
            prod=1
            for x in coeff:
                prod=prod*x%p
            assert prod==(1-pow(alpha,a,p))*pow(1-z,-Q,p)%p
            assert sum(bit(x,p) for x in coeff)%2==(word(alpha,a,p)+bit((1-z)*(1-alpha),p))%2
            checks+=1
    print(f"{checks} exact odd-fibre product and word tests")


def composite_exponent_fibres():
    p,s=1801,15
    # Algebraic replay only; 225 is not a strict-Q3 anchor.
    n=s*s
    z0=next(x for x in range(2,p) if pow(x,n,p)==1
            and pow(x,n//3,p)!=1 and pow(x,n//5,p)!=1)
    checks=0
    for d in (9,25,45,75,225):
        z=pow(z0,n//d,p);h=d//gcd(d,s)
        for a in range(1,s):
            if gcd(a,s)!=1:continue
            values=[(1-pow(z,a+k*s,p))*pow(1-z,-1,p)%p for k in range(s)]
            product=1
            for v in values:product=product*v%p
            assert product==pow(1-pow(z,a*h,p),s//h,p)*pow(1-z,-s,p)%p
            checks+=1
    assert checks==40
    print("40 exact composite exponent-fibre checks")


def actual_anchor():
    M=1<<(n.bit_length()-1)
    assert 6*M<4*n<7*M
    P,nu=top(n,p)
    assert nu==24175 and n//P==b and n//(P//p)%p==t
    assert p%q**2==1 and (p-1)%q**3
    X=nmod_poly([0,1],p)
    H=harmonic(p,b)
    assert H.gcd(X.pow_mod(q**3,H)-1)==(X-alpha)*(X-beta)
    assert q*q>b and pow(beta,q,p)==alpha and alpha!=1 and pow(alpha,q,p)==1
    assert (angle(p,b,t,alpha),angle(p,b,t,beta))==(3046,3677)
    assert regular(p,b,(alpha,beta))==3947
    assert 3947*3046*3677%p==1260 and not bit(1260,p)
    assert bit(-3046*3677,p)==1
    assert bit((1-alpha)*(1-beta),p)==1

    w=[word(beta,1+k*q,p) for k in range(q)]
    assert ''.join(map(str,w))=='0100101111110011001110101111101111011'
    assert sum(w)==25 and pow(2,36,37)==1 and pow(2,18,37)!=1 and pow(2,12,37)!=1
    X2=nmod_poly([0,1],2)
    assert nmod_poly(w,2).gcd(nmod_poly([1]*37,2))==1
    for a in range(1,q):
        assert (sum(word(beta,a+k*q,p) for k in range(q))+word(alpha,a,p))%2==1

    assert len({pow(2,j,q*q) for j in range(1332)})==1332
    assert pow(2,333,q*q)==1252
    masked=[sum(word(beta,s*pow(2,4*j,q*q),p) for s in (1,1252))%2 for j in range(333)]
    # Phi_333(T)=Phi_9(T^37)/Phi_9(T), and Phi_9(T)=T^6+T^3+1.
    Phi=(X2**222+X2**111+1)//(X2**6+X2**3+1)
    assert Phi.degree()==216 and nmod_poly(masked,2).gcd(Phi)==1
    assert nmod_poly(masked,2).gcd(X2**333-1)==X2+1
    assert regular(11,2,())==2 and bit(2,11)
    print("37^57634: p=5477 is fully aligned, locally square, Hasse (-,+); p=11 independently nonsquare")
    print("relative kernel rank 36, full cyclic rank 332, primitive upper component invertible")


if __name__=="__main__":
    finite_fibres()
    composite_exponent_fibres()
    actual_anchor()
