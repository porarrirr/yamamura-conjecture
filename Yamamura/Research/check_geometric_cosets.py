"""Exhaustive integer checks for the coset-projection argument in #871."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, lcm, prod


def prime(x):
    return x > 1 and all(x % a for a in range(2, isqrt(x) + 1))


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def orbit(base, modulus):
    values = [1]
    while (x := values[-1] * base % modulus) != 1:
        values.append(x)
    return values


def chi(x, p):
    v = pow(x, (p - 1) // 2, p)
    assert v in (1, p - 1)
    return 1 if v == 1 else -1


def projected(f, d):
    """All T values, with period d. No complex or floating-point transforms."""
    w, r = divmod(len(f), d)
    assert r == 0
    return [Fraction(sum(f[i::d]), w) for i in range(d)] * w


def energy(f):
    return Fraction(sum(x * x for x in f), len(f))


def check_period(p, r, k, subsets, counts):
    # m = 5*3^t, D = 9. The tail starts after all 3-parts of k have died.
    t0 = 16
    v = sum(gcd(i, k) == 1 for i in range(k))
    base = pow(9, v, r)
    group_b = orbit(base, r)
    length = len(group_b)
    j = (r - 1) // length
    period = length * v
    xi = pow(2, k * pow(k, -1, r), p)
    assert xi != 1 and pow(xi, r, p) == 1
    divs = divisors(period)
    assert v * (r - 1) == period * j
    xs = [25 * pow(9, t - 1, p - 1) % (p - 1)
          for t in range(t0, t0 + 2 * period)]
    assert xs[:period] == xs[period:]
    counts["primes"] += 1
    counts["j>1"] += j > 1
    counts["v>1"] += v > 1
    counts["nonminimal"] += any(d < period and xs[:period] == xs[d:d + period]
                                for d in divs)
    for ds in subsets:
        def sign(z):
            return prod(chi(3 * (1 + pow(z, a, p)), p) for a in ds)

        seq = [sign(pow(2, x, p)) for x in xs[:period]]
        if ds == (9,):
            assert all(f == chi(3 * (1 + pow(2, 25 * 9**t, p)), p)
                       for t, f in enumerate(seq, t0))
        exact, masses = {}, {}
        for d in divs:
            q = projected(seq, d)
            old = [h for h in exact if d % h == 0]
            part = [q[i] - sum(exact[h][i] for h in old) for i in range(period)]
            exact[d], masses[d] = part, energy(part)
            assert sum(masses[h] for h in old) + masses[d] == energy(q)
            assert max(x*x for x in q) <= d * energy(q)
            assert energy(q) <= energy(projected(seq, lcm(v, d)))
            counts["projections"] += 1
            counts["strict_refinements"] += energy(q) < energy(projected(seq, lcm(v, d)))
        assert sum(masses.values()) == 1
        for a in range(v):
            y0 = xs[a] % r
            const = pow(2, xs[a], p) * pow(xi, -y0, p) % p
            assert pow(const, k, p) == 1
            f = [0] + [sign(const * pow(xi, y, p) % p) for y in range(1, r)]
            cycle = [f[y0 * z % r] for z in group_b]
            assert seq[a::v] == cycle
            # Use all eligible prime multipliers up to floor(cuberoot(p))+5
            # for this finite control. The asymptotic argument uses a dyadic range.
            cap = max(h for h in range(1, p) if h**3 <= p) + 5
            pool = [i for i in range(2, min(cap + 1, r))
                    if prime(i) and gcd(i, (p - 1) * 9) == 1]
            if not pool:
                continue
            for e in divisors(length):
                index = e * j
                classes = defaultdict(list)
                for i in pool:
                    classes[pow(i, length // e, r)].append(i)
                chosen = max(classes.values(), key=len)
                s = len(chosen)
                ratios = [i * pow(chosen[0], -1, r) % r for i in chosen]
                group_k = group_b[::e]
                assert all(y in group_k for y in ratios)
                W = 0
                for i, h in combinations(chosen, 2):
                    corr = sum(f[i * y % r] * f[h * y % r] for y in range(1, r))
                    # The Weil bound with y=0 and Y=0 removed. Square as integers.
                    deg = k * (i + h) * sum(ds)
                    assert max(0, k * abs(corr) - k - 1)**2 <= p * (deg - 1)**2
                    W = max(W, corr)
                    counts["pairs"] += 1
                sums = defaultdict(int)
                for x in range(1, r):
                    sums[pow(x, length // e, r)] += f[x]
                assert len(sums) == index
                global_ms = Fraction(sum(z*z for z in sums.values()),
                                     index * len(group_k)**2)
                rhs = Fraction(1, s) + Fraction(W, r - 1)
                local = projected(cycle, e)
                assert energy(local) <= j * global_ms
                assert global_ms <= rhs
                assert max(z*z for z in local) <= index * rhs
                counts["cosets_checked"] += index
                counts["nontrivial_bounds"] += rhs < 1


def main():
    counts = Counter()
    subsets = [ds for i in (1, 2, 3) for ds in combinations((1, 3, 9), i)]
    for p in range(5, 501):
        if not prime(p):
            continue
        r = max(d for d in divisors(p - 1) if prime(d))
        k = (p - 1) // r
        if r > k and 15 % r and pow(2, k, p) != 1:
            check_period(p, r, k, subsets, counts)
    for key, value in sorted(counts.items()):
        print(key, value)


if __name__ == "__main__":
    main()
