"""Exact finite checks for the universal affine rigidity argument."""

from math import isqrt, prod


T = 1_115_000
BANK = ((823, 137), (839, 419), (853, 71), (857, 107),
        (863, 431), (877, 73), (887, 443))
DEGREE = 4


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))


def accepted(p, x):
    value = 3 * (1 + pow(2, x * x, p))
    return x % 2 == 1 and pow(value, (p - 1) // 2, p) in (0, 1)


def check_prime(p, s):
    assert prime(p) and prime(s) and s >= 7
    assert 2 * p**4 <= T**2 and (21 * T)**2 < 400 * 3 * p**4
    q = p - 1
    assert q * 20 <= T
    d, rem = divmod(q, s)
    assert rem == 0 and d % s != 0 and pow(2, d, p) != 1
    good = [accepted(p, x) for x in range(q)]
    domain = [x for x in range(q) if good[x]]
    sizes = []
    stabilizers = []
    assert 15 * DEGREE < s
    for u in range(1, d, 2):
        fibre = {x % s for x in domain if x % d == u}
        assert fibre == {-z % s for z in fibre}
        assert 2 * s < 5 * len(fibre) < 3 * s
        sizes.append(len(fibre))
        stabilizer = [a for a in range(1, s)
                      if {a * z % s for z in fibre} == fibre]
        assert 3 * DEGREE * len(stabilizer) < s - 1
        stabilizers.append(len(stabilizer))

    # Includes maps with nonunit slope modulo the complementary factor.
    universal = 0
    active = 0
    for a in range(q):
        for b in range(q):
            if all(good[(a * x + b) % q] for x in domain):
                universal += 1
                assert a * b % s == 0
                active += int(a % s != 0)
    print(p, s, min(sizes), max(sizes), max(stabilizers), universal, active)
    return good


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert len({s for _, s in BANK}) == len(BANK)
    modulus = prod(s for _, s in BANK)
    assert modulus > T**2
    print("p s min_size max_size max_stabilizer universal active")
    tables = [check_prime(p, s) for p, s in BANK]
    survivors = [x for x in range(T + 1, 21 * T // 20 + 1, 2)
                 if all(good[x % len(good)] for good in tables)]
    # A single accepted input can be translated to another accepted input.
    x, y = survivors[:2]
    shift = y - x
    assert 0 < shift < T
    assert any(any(g and not good[(z + shift) % len(good)]
                   for z, g in enumerate(good)) for good in tables)
    print("product", modulus, "maps tested", sum((p - 1)**2 for p, _ in BANK))
    print("bank survivors", len(survivors), "first pair", x, y, "shift", shift)


if __name__ == "__main__":
    main()
