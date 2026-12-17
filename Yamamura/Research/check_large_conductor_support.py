"""A finite certificate for the last section of large-conductor-support.md.

All arithmetic is integral. The small support list may contain composites:
only a necessary Fermat condition is used when pruning its entries.
"""
from collections import Counter
from math import isqrt, prod

A = 105**2
Q = (3 << 66) + 1
B = Q**2
N = A*B


def small_candidates():
    # Proth test. Every prime factor has 2^66 dividing its predecessor.
    assert pow(5, (Q-1)//2, Q) == Q-1 and (1 << 66)**2 > Q
    unit = next(pow(x, (Q-1)//3, Q) for x in range(2, 100)
                if pow(x, (Q-1)//3, Q) != 1)
    roots = {}
    for m in (Q, B):
        g = pow(unit, Q, m)
        assert pow(g, 3, m) == 1 and g % Q != 1
        roots[m] = [1, g, g*g % m]
        assert len(set(roots[m])) == 3
    # An odd order modulo Q² is one of 1, 3, Q, 3Q.
    candidates = {Q}
    report = Counter()
    for f, m, count in [(1, B, 1), (3, B, 3), (Q, Q, 1), (3*Q, Q, 3)]:
        for r in roots[m][:count]:
            for p in range(r, N//f+1, m):
                if p <= f or p % 2 == 0:
                    continue
                if pow(2, p-1, p) == 1 and pow(p, f, B) == 1:
                    candidates.add(p)
                    report[f] += 1
    print("order buckets before removing duplicates:", list(report[f] for f in (1, 3, Q, 3*Q)))
    return sorted(candidates)


def primes(limit):
    mark = bytearray(limit+1)
    for p in range(2, isqrt(limit)+1):
        if not mark[p]:
            mark[p*p::p] = b"\1" * ((limit - p*p)//p + 1)
    return (p for p in range(7, limit+1, 8) if not mark[p])


def probes(candidates, count):
    # Test only prime bases coprime to every possible small supporting prime.
    modulus = prod(candidates)
    seen = 0
    for p in primes(5_000_000):
        power = 1
        while power*p <= N:
            power *= p
        if 2*power < N < 3*power and modulus % p:
            yield p
            seen += 1
            if seen == count:
                return
    raise ValueError("insufficient probes")


def bit(v, p):
    t = pow(v, (p-1)//2, p)
    assert t == 1 or t == p-1
    return int(t != 1)


def rank(rows):
    pivots = {}
    for v in rows:
        while v:
            i = v.bit_length()-1
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return len(pivots)


def check():
    g = 1 << (N.bit_length()-1)
    assert 6*g < 4*N < 7*g
    divisors = sorted(Q**e * d for e in range(3) for d in range(1, A+1) if A % d == 0)
    assert divisors[0] == 1 and divisors[-1] == N and len(divisors) == 81
    candidates = small_candidates()
    tests = list(probes(candidates, len(candidates) + 160))
    print("root, degree bits:", 105*Q, N.bit_length())
    print("candidates, tests, last prime:", len(candidates), len(tests), tests[-1])
    cols = dict.fromkeys(divisors, 0)
    low = [0]*len(candidates)
    for p in tests:
        # Bits for 1+2^d are the sums of the individual cyclotomic bits
        # over all divisors of d. For d=1 use the positive value 3.
        row = {}
        for d in divisors:
            v = bit(1 + pow(2, d, p), p)
            for e in row:
                if d % e == 0:
                    v ^= row[e]
            row[d] = v
            cols[d] = (cols[d] << 1) + v
        for i, u in enumerate(candidates):
            low[i] = (low[i] << 1) + bit(u % p, p)
    upper = [v for d, v in cols.items() if d % B == 0]
    whole = [v for d, v in cols.items() if d > 1]
    dims = rank(low), rank(low+upper), rank(whole), rank(low+whole)
    print("ranks (small, with upper, all, with all):", dims)
    assert dims == (543, 570, 80, 623)
    total = 0
    for v in whole:
        total ^= v
    assert total and all((v >> len(tests)) == 0 for v in whole)
    print("negative full signs:", total.bit_count())


if __name__ == "__main__":
    check()
