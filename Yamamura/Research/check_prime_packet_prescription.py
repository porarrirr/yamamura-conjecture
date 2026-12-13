"""Exact prime roots in strict Q3 with prescribed pairs of packet signs."""

from itertools import product
from math import gcd, isqrt, lcm

X = 5 << 258
PROBES = (107, 1019)
LIMIT = 100_000


def primes(n):
    table = bytearray([1]) * (n + 1)
    for i in range(2, isqrt(n)+1):
        if table[i]:
            table[i*i::i] = bytes((n-i*i)//i+1)
    return [i for i in range(2, n+1) if table[i]]


def digit(n, p):
    e = 0
    while n >= p:
        n //= p
        e += 1
    return e, n


def pair(q, p):
    def sign(j):
        # Sign of the geometric sum at -2 for an odd exponent.
        v = 3 * (1 - pow(-2, j, p))
        s = pow(v, (p-1)//2, p)
        assert s in (1, p-1)
        return 1 if s == 1 else -1

    a, w = sign(q), sign(q*q)
    return a, a*w


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    ps = primes(LIMIT)
    small = [p for p in ps if 2 < p <= 31]
    step = 2**131
    for p in small:
        _, h = digit(X*X, p)
        step = lcm(step, p, *(p**j - 1 for j in range(1, h)))
    for p in PROBES:
        assert p in ps and digit(X*X, p)[1] == 2
        assert gcd(step, (p-1)//2) == 1
        assert (p-1)//2 in ps and pow(-2, (p-1)//2, p) == 1
    start = (X//step + 1)*step + 1
    found = {}
    for i in range(100_000):
        q = start + step*i
        if any(q % p == 0 for p in ps[:100]):
            continue
        # The order at each prime divisor must be divisible by 2^131.
        if pow(2, q-1, q) != 1:
            continue
        u = q-1
        while u % 2 == 0:
            u //= 2
        for b in range(3, 100):
            if pow(b, (q-1)//2, q) == q-1:
                break
        else:
            continue
        assert u < (q-1)//u and 2**262 > q and (q-1) % step == 0
        assert 6*2**520 < 4*q*q < 7*2**520
        assert all(digit(q*q, p) == digit(X*X, p) for p in small + list(PROBES))
        key = sum((pair(q, p) for p in PROBES), ())
        found.setdefault(key, (i, b, q))
        if len(found) == 16:
            break
    assert set(found) == set(product((-1, 1), repeat=4))
    # Rescue every fixed prime, including the all-positive cell.
    for key, (_, _, q) in found.items():
        rows = {}
        for p in ps:
            if p > 3 and digit(q*q, p)[1] == 2:
                rows.setdefault(pair(q, p), p)
            if (-1, 1) in rows and (1, -1) in rows:
                break
        assert (-1, 1) in rows and (1, -1) in rows
        if key == (1, 1, 1, 1):
            assert rows[(1, -1)] == 101 and rows[(-1, 1)] == 619
            print("all-positive prime", q)
    # Every possible small residue degree divides gcd(q-1,lcm(1..LIMIT)).
    # Build its prime powers without generating the huge lcm.
    for key, (i, b, q) in sorted(found.items()):
        g = 1
        for p in ps:
            a = 1
            while a*p <= LIMIT and (q-1) % (a*p) == 0:
                a *= p
            g *= a
        assert (q-1) % g == 0
        assert all(pow(p, g, q) != 1 for p in ps)
        print("".join("+" if x == 1 else "-" for x in key), i, b)
    print("step", step, "prime count", len(ps), "band depths",
          [digit(X*X, p)[0] for p in PROBES])


if __name__ == "__main__":
    main()
