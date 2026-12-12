#!/usr/bin/env python3
"""Four exact valuation-one stationary witnesses: direct finite fields and two lifts."""
from math import isqrt
from flint import nmod_poly

ROWS=[
    (3249,19,1796147,279807,2773195567250,948917),
    (3249,9,16438141,12624702,264486347933938,7411614),
    (6561,729,1288873,29372,1497613744960,176404),
    (6561,729,14391919,10647741,102139718845283,7888371),
]

def exact_cert(n,d,p,x,z,delta):
    assert all(p%i for i in range(2,isqrt(p)+1))
    assert p>n and n%d==0 and (p-1)%d==0
    assert pow(x,d,p)==1
    assert all(pow(x,d//ell,p)!=1 for ell in (3,19) if d%ell==0)
    F=nmod_poly([1]+[pow(j,-1,p) for j in range(1,n+1)],p)
    G=nmod_poly([1]*n,p)
    assert F.gcd(G)==nmod_poly([-x,1],p)
    assert F.gcd(F.derivative())==nmod_poly([-x,1],p)
    assert F.derivative()==G
    M=p*p
    assert z==pow(x,p,M) and z%p==x and pow(z,n,M)==1

    # Independent recurrence for inverses modulo p, then lift each by
    # Newton; Horner uses no modular inversion modulo p².
    iv=[0,1]
    for j in range(2,n+1):
        iv.append((-(p//j)*iv[p%j])%p)
    h=0
    for j in range(n,0,-1):
        y=iv[j]
        inv=y*(2-j*y)%M
        assert j*inv%M==1
        h=(h*z+inv)%M
    h=(h*z+1)%M
    acc=1;power=1
    for j in range(1,n+1):
        power=power*z%M
        acc=(acc+power*pow(j,-1,M))%M
    assert h==acc==p*delta and 0<delta<p
    print(n,"p",p,"conductor",d,"root",x,"lift",z,"divided digit",delta)

if __name__=="__main__":
    for t in ROWS:
        exact_cert(*t)
