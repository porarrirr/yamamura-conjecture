"""Exact mixed-conductor cyclotomic norms; no harmonic-band assumption.

Run: python3 Yamamura/Research/mixed_cyclotomic_norm.py
Optional independent GF(p) resultants (slower): append --independent.
Packed cyclic convolution adapted from PR #94.
"""
from math import gcd, lcm, isqrt, prod, factorial
from time import monotonic
import sys


def conv(a, b):
    n = len(a)
    c = n * max(map(abs, a)) * max(map(abs, b))
    if not c:
        return [0] * n
    w = (c.bit_length() + 9) // 8

    def pack(x):
        h = max(map(abs, x))
        return (int.from_bytes(b''.join((v+h).to_bytes(w, 'little') for v in x), 'little')
                - int.from_bytes(h.to_bytes(w, 'little') * n, 'little'))

    raw = (pack(a)*pack(b) + int.from_bytes(c.to_bytes(w, 'little')*(2*n-1), 'little')).to_bytes(w*(2*n-1), 'little')
    v = [int.from_bytes(raw[i*w:(i+1)*w], 'little') - c for i in range(2*n-1)]
    return [v[i] + (v[i+n] if i+n < len(v) else 0) for i in range(n)]


def norm(a, modulus=None):
    """Norm of a(zeta_d) with d=len(a), odd; optionally modulo any M>=2."""
    d = len(a)
    assert d > 0 and d % 2
    if d == 1:
        return a[0] if modulus is None else a[0] % modulus
    q = next((q for q in range(3, isqrt(d)+1, 2) if d % q == 0), d)
    m = d // q
    repeated = m % q == 0
    r = q if repeated else q-1
    u = 0 if repeated else pow(q, -1, m)
    B = None if modulus is None else modulus * factorial(r)

    def reduce(v):
        return v if B is None else [c % B for c in v]

    def trace(v):
        if repeated:
            return reduce([q*v[q*j] for j in range(m)])
        t = [0]*m
        for j, c in enumerate(v):
            t[u*j % m] += c*(q-1 if j % q == 0 else -1)
        return reduce(t)

    a = reduce(a)
    power = [1] + [0]*(d-1)
    traces = []
    for _ in range(r):
        power = reduce(conv(power, a))
        traces.append(trace(power))
    e = [[1] + [0]*(m-1)]
    for k in range(1, r+1):
        acc = [0]*m
        for j in range(1, k+1):
            for i, c in enumerate(conv(e[k-j], traces[j-1])):
                acc[i] += c if j % 2 else -c
        acc = reduce(acc)
        assert all(c % k == 0 for c in acc), (d, k)
        if B is not None:
            B //= k
        e.append([c//k for c in acc])
    return norm(e[r], modulus)


def coeff(n, d, L):
    a = [0]*d
    a[0] = L
    for k in range(1, n+1):
        a[k % d] += L//k
    return a


def strip(x, L):
    while (g := gcd(x, L)) > 1:
        x //= g
    return x


def divisors(n):
    return [d for d in range(3, n+1, 2) if n % d == 0]


def audit(n):
    L = lcm(*range(1, n+1))
    t = monotonic()
    R = {d: norm(coeff(n, d, L)) for d in divisors(n)}
    assert all(a > 0 for a in R.values())
    S = {d: strip(a, L) for d, a in R.items()}
    for d, a in S.items():
        assert isqrt(a)**2 != a
        assert all(gcd(a, b) == 1 for e, b in S.items() if e != d)
        print(n, d, R[d].bit_length(), a.bit_length(), "private nonsquare")
    print("rank", len(S), "seconds", round(monotonic()-t, 3))
    return R


def main():
    import sympy as sp
    import random
    x = sp.symbols('x')
    rng = random.Random(22)
    count = 0
    for d in [3,5,7,9,15,21,25,27,35,45,63,75,105]:
        for _ in range(3):
            a = [rng.randrange(-4,5) for _ in range(d)]
            z = int(sp.resultant(sp.cyclotomic_poly(d,x), sum(c*x**i for i,c in enumerate(a)), x))
            assert norm(a) == z
            for M in [2,8,9,15,49,125,1000,883**2]:
                assert norm(a,M) == z % M
                count += 1
    print("39 exact and", count, "modular independent controls")
    for n in (25,49,441):
        R = audit(n)
    n = 441
    L = lcm(*range(1,n+1))
    for d,z in R.items():
        for M in [8,9,49,883**2,3529,43**2]:
            assert norm(coeff(n,d,L),M) == z % M
            count += 1
    print("total modular checks",count)
    for p in [883,3529]:
        assert sp.isprime(p) and sp.n_order(4,p) == n
        vals = {d:1 for d in R}
        a = coeff(n,n,L)
        for j in range(1,n):
            z = pow(4,j,p)
            v = 0
            for c in reversed(a):
                v = (v*z+c) % p
            d = n//gcd(j,n)
            vals[d] = vals[d]*v % p
        assert all(vals[d] == R[d] % p for d in R)
        print("split independent Horner",p,vals)
    n,p = 3249,3251
    assert sp.isprime(p) and n//(1 << (n.bit_length()-3)) == 6
    L = lcm(*range(1,n+1))
    vals = [norm(coeff(n,d,L),p*p) for d in divisors(n)]
    assert vals == [5557421,2236290,2652410,2015997,3202883,3629272,8076090,725902]
    P = prod(vals) % (p*p)
    assert P == 1745558 and pow(P % p,(p-1)//2,p) == p-1
    print("actual out-of-band witness",n,p,vals,P,P%p)
    if "--independent" in sys.argv:
        for d,v in zip(divisors(n),vals):
            f = sp.Poly(sp.cyclotomic_poly(d,x),x,modulus=p)
            g = sp.Poly.from_list([c%p for c in reversed(coeff(n,d,L))],x,modulus=p)
            assert int(f.resultant(g)) % p == v % p
        print("8 independent GF(p) resultants passed")


if __name__ == "__main__":
    main()
