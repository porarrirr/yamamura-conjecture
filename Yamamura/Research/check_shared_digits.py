"""Exact small controls for SharedHarmonicDigits. Run with Python 3 and SymPy."""
from collections import defaultdict
from math import gcd, isqrt, lcm, prod

from sympy import Poly, Symbol, cyclotomic_poly, n_order, primerange

x = Symbol("x")


def short(j):
    denom = lcm(*range(1, j+1))
    return Poly.from_list([denom // i for i in range(j, 0, -1)], x, domain="ZZ")


def actual(p, j, t, d, e):
    # Produce an odd square in the digit interval, testing the exact inequalities.
    step = lcm(t, d)
    while True:
        m = (isqrt(j*p**e - 1)//step + 1) * step
        while m % 2 == 0 or m % p == 0:
            m += step
        if m*m < (j+1)*p**e:
            assert j*p**e <= m*m < p**(e+1) and m*m % step == 0
            return m*m, e
        e += 1


def run():
    small = (3, 5, 7, 9)
    ds = tuple(range(3, 36, 2))
    phi = {d: Poly(cyclotomic_poly(d, x), x, domain="ZZ") for d in ds}
    hits = defaultdict(list)
    integers = {}
    checks = 0
    for j in range(1, 21):
        g = short(j)
        for d in ds:
            c = int(phi[d].resultant(g))
            assert c
            integers[j, d] = c
            for p in primerange(j+1, 98):
                if gcd(d, p) != 1:
                    continue
                r = g.set_modulus(p).gcd(phi[d].set_modulus(p)).degree()
                checks += 1
                assert (r > 0) == (c % p == 0)
                if r:
                    h = int(n_order(p, d))
                    assert r % h == 0
                    hits[p, j].append((d, h))
    base = prod(integers[j, t] for j in range(1, 21) for t in small)
    counts = []
    for a in (2, 4, 8, 16, 32):
        incidences = []
        for (p, j), labels in sorted(hits.items()):
            assert sum(h for d, h in labels) < j
            assert sum(j <= a*h for d, h in labels) < a
            t = next((d for d, h in labels if d in small), None)
            if t:
                for d, h in labels:
                    if d not in small and j <= a*h:
                        n, e = actual(p, j, t, d, 1)
                        incidences.append((p, j, d, n, e))
        assert pow(base, a-1) % prod(i[0] for i in incidences) == 0
        counts.append(len(incidences))
    print("comparisons, nonempty fibres, hits:", checks, len(hits), sum(map(len, hits.values())))
    print("incidences at A = 2,4,8,16,32:", counts)

    # A real repeated prime across two different prime powers and conductors.
    p, j, t = 439, 144, 3
    g = short(j)
    for d, z in [(t, 267), (73, 415), (219, 246)]:
        assert n_order(z, p) == d and g.eval(z) % p == 0
    n1, e1 = actual(p, j, t, 73, 2)
    n2, e2 = actual(p, j, t, 219, e1+1)
    print("repeated prime: (n,e) =", (n1, e1), (n2, e2))


if __name__ == "__main__":
    run()
