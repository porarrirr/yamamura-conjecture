"""Exact small-distance and random-shift expectation checks. Python 3.12."""
from itertools import product
from math import gcd, prod


def jacobi(a, b):
    sign = 1
    while (a := a % b):
        while a % 2 == 0:
            a //= 2
            if b % 8 in (3, 5):
                sign *= -1
        if a % 4 == b % 4 == 3:
            sign *= -1
        a, b = b, a
    return sign if b == 1 else 0


def factors(m):
    return [p for p in range(3, m+1, 2) if m % p == 0 and
            all(p % d for d in range(3, p, 2))]


def check_fibres():
    classes = points = 0
    for m in range(3, 50, 2):
        ps = factors(m)
        r, n = prod(ps), m*m
        s = n//r
        for a in range(1, 2*s, 2):
            if gcd(a, s) != 1:
                continue
            classes += 1
            bits, bs = [], []
            for t in range(r):
                v = a+2*s*t
                b = pow(v, -1, 2*n)
                bs.append(b)
                sign = jacobi((1 << b)-1, (1 << n)+1)
                assert sign == (-1 if n < 2*v < 3*n else 1)
                bits.append(int(sign == -1))
                points += 1
            length = sum(bits)
            assert abs(2*length-r) == 1
            assert sum(bits[t] ^ bits[(t+length) % r] for t in range(r)) == r-1
            for p in ps:
                assert all((bs[t]-bs[(t+r//p) % r]) % (2*n//p) == 0
                           for t in range(r))
    print("unit classes, literal Jacobi symbols:", classes, points)


def exact_distance(r):
    # Sum all lower-period spaces, not just the arithmetic columns.
    words = {0}
    for p in factors(r):
        period = r//p
        for j in range(period):
            v = sum(1 << i for i in range(j, r, period))
            words |= {w ^ v for w in words}
    target = (1 << (r//2))-1
    return min((target ^ w).bit_count() for w in words)


def check_cubes(r):
    ps = factors(r)
    size = 1 << len(ps)
    count = total = 0
    mask = (1 << r)-1
    length = r//2
    target = sum(1 << i for i in range(r) if i*length % r < length)
    for shifts in product(*(range(r//p, r, r//p) for p in ps)):
        w = target
        for h in shifts:
            w ^= ((w << h) & mask) | (w >> (r-h))
        assert (w ^ (((w << 1) & mask) | (w >> (r-1)))).bit_count() == size
        count += 1
        total += w.bit_count()
    assert count == prod(p-1 for p in ps)
    assert 8*total >= r*count
    print("R, choices, total weight:", r, count, total)


def prime_orders(m):
    n = m*m
    assert n >> (n.bit_length()-3) == 6
    prime = bytearray([1])*(n+1)
    for a in range(2, n+1):
        if prime[a]:
            prime[2*a::a] = bytes(n//a-1)
    total = negative = eligible = placed = 0
    for b in range(n//6+1, n//4+1):
        if not prime[b]:
            continue
        total += 1
        v = pow(b, -1, 2*n)
        if n < 2*v < 3*n:
            continue
        negative += 1
        p = 2*b+1
        if not (2*p <= n < 3*p and prime[p] and pow(2, b, p) == 1):
            continue
        eligible += 1
        if pow(3*(pow(2, n, p)+1), b, p) == p-1:
            placed += 1
    print("m, prime orders, negative, eligible, placed:",
          m, total, negative, eligible, placed)


if __name__ == "__main__":
    check_fibres()
    for m in (631, 645):
        prime_orders(m)
    for r in (3, 5, 15, 21, 33, 35):
        d = exact_distance(r)
        assert 8*(1 << len(factors(r)))*d >= r
        print("R, exact distance:", r, d)
    for r in (3, 15, 35, 105, 1155, 15015):
        check_cubes(r)
