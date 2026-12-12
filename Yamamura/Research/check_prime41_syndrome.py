#!/usr/bin/env python3
"""Check the projected conductor-41 word and isolated rational witnesses."""
from math import isqrt, prod
from flint import nmod_poly

Q, S0 = 41, 95941603
N = (Q*S0)**2
S = (1,27,32,3)
H = (1,10,18,16,37)


def isprime(n):
    return n > 1 and all(n % d for d in range(2,isqrt(n)+1))


def digits(n, p):
    P,nu=1,0
    while P*p<=n:
        P*=p
        nu+=1
    return nu,n//P,n//(P//p)%p,n//(P//p**2)%p


def word(p, roots):
    def bit(r,a):
        u=(1-pow(r,a,p))*pow(1-r,-1,p)%p
        assert u
        return int(pow(u,(p-1)//2,p)==p-1)
    return tuple(sum(bit(r,s*h) for r in roots for s in S)%2 for h in H)


def p83():
    p=83
    nu,b,t,g=digits(N,p)
    assert (nu,b,t,g)==(9,82,64,0)
    roots=(9,75,37,31)
    m=p**3
    h=(p-1)*p*p+t*p+g
    units=[]
    for x,d in zip(roots,(2,1,1,2)):
        r=pow(x,p*p,m)
        z=1
        w=0
        for i in range(1,h+1):
            z=z*r%m
            a,K=i,p*p
            while a%p==0:
                a//=p
                K//=p
            w=(w+K*pow(a,-1,m)*z)%m
        assert w%p**d==0 and w//p**d%p!=0
        units.append(w//p**d%p)
    assert units==[67,23,33,24]
    X=nmod_poly([0,1],p)
    B=nmod_poly([0]+[pow(j,-1,p) for j in range(1,b+1)],p)
    assert B.gcd(X.pow_mod(N,B)-1)==(X-1)*prod(X-x for x in roots)
    # Repeated H zeros require the additional factor p for the
    # polynomial period; all geometric roots have degree dividing 22.
    assert X.pow_mod(p*(p**22-1),B//X)==1
    assert all(pow(p,j,S0)!=1 for j in range(1,23))
    return word(p,(75,37))


def harmonic(x,k,m):
    y=1
    s=0
    for j in range(1,k+1):
        y=y*x%m
        s=(s+y*pow(j,-1,m))%m
    return s


def isolated(p,r,nu,b,t,angle):
    assert isprime(p) and N%p
    assert digits(N,p)[:3]==(nu,b,t)
    assert all(pow(p,j,S0)!=1 for j in range(1,b+1))
    # Higher 41-power components have residue degree > b (LTE).
    v=1 if (p-1)%(Q*Q) else 2
    assert (p-1)%Q==0 and (p-1)%Q**(v+1)
    assert Q**(3-v)>b
    X=nmod_poly([0,1],p)
    B=nmod_poly([0]+[pow(j,-1,p) for j in range(1,b+1)],p)
    assert B.gcd(X.pow_mod(Q*Q,B)-1)==X-r
    assert pow(r,Q,p)==1 and r!=1
    # p^nu F(eta) to precision p^2; residue degree one so all
    # the Frobenius twists leave r unchanged.
    m=p*p
    x=pow(r,p,m)
    lnum=(1-pow(x,p,m)-pow(1-x,p,m))%m
    assert lnum%p==0
    L=lnum//p
    A=sum(pow(r,a,p) for a in range(b))%p
    E=(harmonic(x,b,m)+p*(A*L+pow(r,b,p)*harmonic(r,t,p)))%m
    assert E==p*angle and 0<angle<p
    return word(p,(r,))


if __name__=="__main__":
    assert isprime(S0) and isprime(Q)
    assert S==tuple(pow(6,5*j,Q) for j in range(4))
    assert H==tuple(pow(6,8*j,Q) for j in range(5))
    assert len({pow(6,j,Q) for j in range(40)})==40
    w0=p83()
    w1=isolated(10169,931,4,1447,4,8429)
    w2=isolated(1714621,1285398,3,3,119282,351782)
    assert (w0,w1,w2)==((0,1,0,0,0),(0,0,1,0,0),(0,1,1,1,1))
    residual=tuple((a+b+c)%2 for a,b,c in zip(w0,w1,w2))
    assert residual==(0,0,0,1,1)
    print("Verified isolated valuation-one prime witnesses 10169 and 1714621")
    print("The conductor-41 primitive projected sum of the three known contributions is T^3+T^4.")
