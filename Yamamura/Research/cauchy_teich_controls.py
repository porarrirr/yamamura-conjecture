from sys import argv
from sympy import isprime, n_order
from sympy.polys.galoistools import gf_gcd, gf_pow_mod, gf_sub
from sympy.polys.domains import ZZ

rows = [list(map(int, line.split())) for line in open(argv[1])]
assert len(rows) == 562
c = 0
for q, p, m, f in rows:
    if m > 100:
        continue
    H = [pow(j, -1, p) for j in range(m, 0, -1)]
    a = gf_gcd(H, gf_sub(gf_pow_mod([1, 0], q*q, H, p, ZZ), [1], p, ZZ), p, ZZ)
    b = gf_gcd(H, gf_sub(gf_pow_mod([1, 0], q, H, p, ZZ), [1], p, ZZ), p, ZZ)
    assert len(a) == len(b)
    c += 1
assert c == 210
print("independent SymPy checks:", c)
for q, p in [(29, 78017), (73, 5934307)]:
    n = q**6
    b = int(n_order(p, q))
    t, v = 0, p**b - 1
    while v % q == 0:
        t += 1
        v //= q
    Q = q**(6-t)
    e = 1
    while p**(e+1) <= n:
        e += 1
    m = n//p**e
    assert isprime(q) and isprime(p) and b >= 3 and t == 4
    assert b*Q <= m < b*Q+(Q*Q+1)//2
    print(q, p, n, b, t, Q, e, m, b*Q, b*Q+(Q*Q+1)//2)
