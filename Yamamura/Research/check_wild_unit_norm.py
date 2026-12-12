"""Exact one-layer tame residue certificate; no full discriminant computed."""
from math import isqrt, prod

p, s = 7129, 21387
n = s*s
assert all(p % d for d in range(2, isqrt(p)+1))
assert s == 3*p and n == 457403769
k = n.bit_length()-1
assert 3*2**k <= 2*n and 4*n < 7*2**k
assert p**2 <= n < p**3 and n % p**2 == 0 and n % p**3
r = n//p**2
assert r == 9
h = lambda z: sum(pow(i,-1,p)*pow(z,i,p) for i in range(1,10)) % p
assert h(1) == 0
z = 1726
assert pow(z,9,p) == 1 and pow(z,3,p) != 1
vals = [h(pow(z,j,p)) for j in range(1,9)]
assert vals == [7077,889,2463,7122,2154,5856,5436,4649]
assert prod(vals[j-1] for j in (3,6)) % p == 1361
assert prod(vals[j-1] for j in (1,2,4,5,7,8)) % p == 924
assert prod(vals) % p == 2860
assert pow(2860,(p-1)//2,p) == p-1
print("PASS: hard ramified tame-unit control", n, p, vals, prod(vals)%p)
