"""Exact finite arithmetic for the family n=(67*11^k)^2, k>=1.
The infinite implication is proved in the accompanying mathematical note.
"""
from math import gcd

p, m, c = 11, 67**2, 3
assert p**c <= m < p**(c+1) and m//p**c == 3
assert gcd(p,m) == 1 and m%5 == 4 and m%11 == 1
assert pow(3,5,p)==1 and 3%p != 1
mod = p**2
h = 0
for j in range(1,m+1):
    a,u = 0,j
    while u%p == 0:
        a += 1
        u //= p
    assert a <= c
    h = (h + p**(c-a)*pow(u,-1,mod))%mod
assert h == 55 and h%p == 0 and h != 0
# 4X(X-1)(X-3)=X+X^2/2+X^3/3 mod 11
assert [12%p,-16%p,4%p] == [pow(j,-1,p) for j in (1,2,3)]
g = ((pow(3,m,p)-1)*pow(2,-1,p))%p
assert g==7 and pow(g,(p-1)//2,p)==p-1
print('normalized harmonic sum mod 121:',h)
print('unramified resultant squareclass witness mod 11:',g)
print('first square degree:', (67*11)**2)
