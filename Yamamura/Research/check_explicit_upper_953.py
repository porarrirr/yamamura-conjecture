"""Actual isolated full discriminant witness at n=953²."""
from math import isqrt
from time import monotonic

from flint import nmod_poly


def main():
    t=monotonic()
    q,p,r=953,9082091,6048412
    n=q*q
    assert all(p%d for d in range(2,isqrt(p)+1))
    assert p==10*n+1 and pow(r,n,p)==1 and pow(r,q,p)!=1
    x=nmod_poly([0,1],p)
    F=nmod_poly([1]+[pow(j,-1,p) for j in range(1,n+1)],p)
    G=nmod_poly([1]*n,p)
    assert F.derivative()==G and F.gcd(G)==x-r
    pp=p*p
    y=pow(r,p,pp)
    assert pow(y,n,pp)==1 and y%p==r
    v=0
    for j in range(n,0,-1):
        v=(v*y+pow(j,-1,pp))%pp
    v=(v*y+1)%pp
    power=1
    w=1
    for j in range(1,n+1):
        power=power*y%pp
        w=(w+pow(j,-1,pp)*power)%pp
    assert v==w==p*3292148
    print(n,p,"unique root",r,"lift",y,"divided digit",v//p,
          "seconds",round(monotonic()-t,2))

if __name__=="__main__":
    main()
