"""Exact small controls for compressed-fourier.md, using the standard library."""
from collections import Counter
from itertools import product
from math import gcd, lcm, prod


def factor(n):
    d = 2
    while d * d <= n:
        if n % d == 0:
            a = 0
            while n % d == 0:
                n //= d
                a += 1
            yield d, a
        d += 1
    if n > 1:
        yield n, 1


def order(x, q, multiple):
    for p, _ in factor(multiple):
        while multiple % p == 0 and pow(x, multiple // p, q) == 1:
            multiple //= p
    return multiple


def local_partition():
    totals = Counter()
    for m in range(3, 106, 2):
        n = m * m
        fac = list(factor(m))
        phi = prod((r - 1) * r ** (2*a-1) for r, a in fac)
        for x in range(1, n + 1):
            if gcd(x, m) > 1:
                continue
            B = H = F = V = A = 1
            for r, a in fac:
                f = order(x, r, r - 1)
                j = 1
                while j < 2*a and pow(x, f, r ** (j+1)) == 1:
                    j += 1
                b = r ** (2*a-j)
                B *= b
                H *= f
                F = lcm(F, b*f)
                totals['local coordinates'] += 1
                if j == 2:
                    V *= r
                    A *= f
                if j >= 3:
                    totals['high lifts'] += 1
            assert F == order(x, n, phi) and F % B == 0
            t, Q = F // B, n // B
            k = len(fac)
            assert m * H ** (2**k-1) <= (m*t) ** (2**k-1)
            assert A <= V and A <= (t * (m//V)**2) ** k
            assert B * V**2 <= n
            totals['units'] += 1
            for Y in (1, 2, m):
                assert (x*F <= n*Y) == (x*t <= Q*Y)
                totals['intervals'] += 1
    return totals


def moment(s, q, j):
    counts = Counter((x-y) % q for x in s for y in s)
    return sum(v**j for v in counts.values())


def energy():
    totals = Counter()
    for v in (3, 5, 7, 11, 13, 15, 17, 21, 33, 35, 105):
        q = v*v
        primes = [r for r, _ in factor(v)]
        full = [x for x in range(q) if all(pow(x, r-1, r*r) == 1 for r in primes)]
        assert len(full) == prod(r-1 for r in primes)
        e3 = moment(full, q, 3)
        divisors = [[i for i in range(1, r) if (r-1) % i == 0] for r in primes]
        for fs in product(*divisors):
            s = [x for x in full if all(pow(x, f, r*r) == 1 for f, r in zip(fs, primes))]
            assert len(s) == prod(fs)
            assert len(full) * moment(s, q, 2)**2 <= len(s)**3 * e3
            totals['energy comparisons'] += 1
            if v > 35:
                continue
            for length in (4, 6):
                # Treat every coset hit by the short interval, using exact integer products.
                for top in (4, 10, 16):
                    remaining = {b for b in range(1, top+1) if gcd(b, v) == 1}
                    while remaining:
                        c = min(remaining)
                        hits = remaining.intersection({c*u % q for u in s})
                        if top >= q:
                            hits = {b for b in remaining if b % q in {c*u % q for u in s}}
                        remaining -= hits
                        counts = Counter(prod(z) for z in product(hits, repeat=length))
                        residues = {pow(c, length, q)*u % q for u in s}
                        assert all(z % q in residues for z in counts)
                        assert len(counts) <= len(s)*(1 + top**length//q)
                        assert len(hits)**length <= max(counts.values()) * len(counts)
                        totals['coset blocks'] += 1
                        totals['wrapped blocks'] += int(max(counts) >= q)
                        totals['multiple hits'] += int(len(hits) > 1)
    return totals


def conductor_controls():
    """Check the recurrence, including omitted and partly retained primes."""
    totals = Counter()
    for m in range(3, 106, 2):
        fac = list(factor(m))
        K = 2**(len(fac)-1)
        for es in product(*(range(2*a+1) for _, a in fac)):
            d = prod(r**e for (r, _), e in zip(fac, es))
            if d == 1:
                continue
            phi = prod((r-1)*r**(e-1) for (r, _), e in zip(fac, es) if e)
            D = m*m//d
            for x in range(1, d+1):
                if gcd(x, d) != 1:
                    continue
                B = H = 1
                fs = []
                ds = []
                for (r, a), e in zip(fac, es):
                    f = order(x, r, r-1) if e else 1
                    j = int(e > 0)
                    while j < e and pow(x, f, r**(j+1)) == 1:
                        j += 1
                    B *= r**(e-j)
                    H *= f
                    fs.append(f)
                    ds.append(r**(2*a-e))
                F = order(x, d, phi)
                assert F % B == 0
                # T = t m / H. Use integer numerators throughout.
                t = F//B
                un, ud = m, H
                for i, (f, loss) in enumerate(zip(fs, ds)):
                    if i == 0:
                        assert f <= t
                    else:
                        assert f*H*ud <= t*m*un
                        if loss > 1:
                            assert f <= loss
                    un *= f
                    ud *= loss
                assert un * D == m * ud
                totals['all'] += 1
                if D**K <= m:
                    assert m * D**(K-1) * H**(2*K-1) <= (t*m)**(2*K-1)
                    totals['in range'] += 1
                    if any(loss > 1 for loss in ds[1:]):
                        totals['skipped step'] += 1
                    elif D > 1:
                        totals['first only'] += 1
    return totals


if __name__ == "__main__":
    print(dict(local_partition()))
    print(dict(energy()))
    print(dict(conductor_controls()))
