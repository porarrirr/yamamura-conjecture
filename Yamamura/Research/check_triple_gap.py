"""Finite part of the all-exponent argument in two-ended-cyclotomic.md."""

from math import isqrt, prod


def c(h):
    return (1 << (2 * h)) - (1 << h) + 1


def check_lifts(h):
    """Exact lifting of indices j of alpha^(2j+1), up to 160 bits."""
    a = (2 * (1 << h) - 1) // 3
    d = 3 * a * a + 1
    modulus = 1 << 160
    # alpha^(2j+1) = b sqrt(3) + v sqrt(d).
    # The shift at precision t is multiplication by
    # (alpha^2)^(2^t) = e + f sqrt(3d).
    candidates = [(0, a, 1)]
    e, f = 6 * a * a + 1, 2 * a
    tested = 0
    for t in range(160):
        step = 1 << t
        assert e % step == 1 % step and f % step == 0
        assert (e*e - 3*d*f*f) % modulus == 1
        updated = []
        for j, b, v in candidates:
            assert 0 <= j < step and (3*b + 1) % step == 0
            assert (d*v*v - 3*b*b) % modulus == 1
            for i, x, y in ((j, b, v), (j + step, e*b + d*f*v, e*v + 3*f*b)):
                tested += 1
                if (3*x + 1) % (2 * step) == 0:
                    updated.append((i, x % modulus, y % modulus))
        candidates = updated
        e, f = (e*e + 3*d*f*f) % modulus, (2*e*f) % modulus
    assert all(j > 10**20 * h**2 for j, _, _ in candidates)
    return tested, len(candidates), min(j for j, _, _ in candidates)


def main():
    for h, factors in [(9, [3, 87211]), (27, [3, 163, 135433, 272010961])]:
        assert prod(factors) == c(h)
        assert all(all(p % r for r in range(2, isqrt(p)+1)) for p in factors)
    for q, p in [(135433, 5), (272010961, 7)]:
        assert q % 24 == 1 and pow(q, (p-1)//2, p) == p-1
        assert pow(2, 24, p) == 1
    small = 0
    records = []
    for h in range(3, 100, 2):
        for k in range(h + 2, 160, 2):
            z, rem = divmod(c(k), c(h))
            assert rem or isqrt(z)**2 != z
            small += 1
        records.append(check_lifts(h))
    print("small pairs", small, "values of h", len(records))
    print("lift tests", sum(t for t, _, _ in records),
          "final classes", sum(n for _, n, _ in records),
          "least index", min(j for _, _, j in records))


if __name__ == "__main__":
    main()
