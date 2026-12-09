"""Independent integer profile and actual harmonic quotient checks."""
import itertools
import random
import sympy as S

rng = random.Random(397396)
for _ in range(3000):
    n = rng.randrange(1, 7)
    cols = [sorted([rng.randrange(0, 8) for _ in range(rng.randrange(1, 6))],
                   reverse=True) for _ in range(n)]
    b = [[sum(a >= j for a in c) for j in range(1, 8)] for c in cols]
    o = sum(sum(row[j] for row in b) % 2 for j in range(7))
    a = sorted(sum(cols, []))
    alt = sum((-1)**(len(a)-1-i)*v for i, v in enumerate(a))
    energy = min(sum(sum(s*row[j] for s, row in zip(sign, b))**2
                     for j in range(7))
                 for sign in itertools.product((-1, 1), repeat=n))
    assert alt == o and 0 <= alt <= max(a) and (energy-alt) % 4 == 0

count = 0
for p in (3, 5, 7, 11, 37):
    for h in range(1, 5):
        E = (p-1)*p**(h-1)
        for T in range(1, 9):
            for lam in ((1,) if p == 3 else (1, 2, 3)):
                for f in range(1, 6):
                    k = E*T + lam*p**(h-1)
                    layers = [f*min(E, max(0, k-(i-1)*E)) for i in range(1, T+3)]
                    assert sum(layers) == f*k
                    assert [i+1 for i, b in enumerate(layers) if b % 2] == (
                        [T+1] if f*lam % 2 else [])
                    count += 1
assert count == 2080

s, p = 10041, 11
n = s*s
k = n.bit_length()-1
assert 6*(1 << k) <= 4*n < 7*(1 << k) and n % p != 0
e, z = 0, 1
while z*p <= n:
    z *= p
    e += 1
m = n//z
assert (e, m) == (7, 5)
x = S.symbols('x')
H = S.Poly(sum(pow(i, -1, p)*x**i for i in range(1, m+1)), x, modulus=p)
a, v, k = S.Poly(x, x, modulus=p), S.Poly(1, x, modulus=p), n
while k:
    if k & 1:
        v = (v*a).rem(H)
    a = (a*a).rem(H)
    k //= 2
assert S.gcd(H, v-1) == S.Poly(x*x+x+1, x, modulus=p)
M, out = p*p, [0, 0]
for j in range(2):
    step = p**(e-j)
    for i in range(1, n//step+1):
        if i % p == 0:
            continue
        val = p**j*pow(i, -1, M) % M
        t = i*step % 3
        if t == 0:
            out[0] += val
        elif t == 1:
            out[1] += val
        else:
            out[0] -= val
            out[1] -= val
assert [v % M for v in out] == [99, 55]
print("PASS: 3000 Smith profiles; 2080 wild shell cells; actual hard control")
