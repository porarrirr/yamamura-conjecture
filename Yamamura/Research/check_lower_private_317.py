#!/usr/bin/env python3
from math import isqrt
from flint import nmod_poly

q,p=79,317;n=q*q
assert all(p%i for i in range(2,isqrt(p)+1))
assert all(q%i for i in range(2,isqrt(q)+1))
assert 3*4096<2*n and 4*n<7*4096
P=p*p
C=[p]+[(p*pow(j,-1,P) if j%p else pow(j//p,-1,P))%P for j in range(1,n+1)]
X=nmod_poly([0,1],p)
g=nmod_poly([1]*n,p)
B=nmod_poly([c%p for c in C],p)
assert g.gcd(B)==X-218
assert p==4*q+1 and pow(p,q,n)==1 and p%n!=1
short=nmod_poly([0]+[pow(j,-1,p) for j in range(1,n//p+1)],p)
assert short.degree()==19 and g.gcd(short)==X-218
assert pow(218,q,p)==1 and 218!=1
root=4973
assert root%p==218 and pow(root,n,P)==1
v=0
for a in reversed(C):v=(v*root+a)%P
u=sum(a*pow(root,j,P) for j,a in enumerate(C))%P
assert u==v==p*296 and 0<296<p
print('n=6241 p=317 full gcd X−218, order 79, lift 4973, digit 296, full valuation one')
