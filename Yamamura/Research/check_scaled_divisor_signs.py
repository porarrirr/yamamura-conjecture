"""Exact checks for scaled-divisor-signs.md. Python 3.12, standard library."""

from itertools import combinations
from math import isqrt, prod


def primes_to(limit):
    prime = bytearray(b"\1") * (limit + 1)
    prime[:2] = b"\0\0"
    for i in range(2, isqrt(limit) + 1):
        if prime[i]:
            prime[i*i::i] = bytes((limit - i*i) // i + 1)
    return prime


def sign(a, p):
    t = pow(a, (p - 1) // 2, p)
    return -1 if t == p - 1 else t


def corners():
    # Fixed small scales so that every corner ratio can be checked.
    bound = 12000
    prime = primes_to(bound)
    pairs = masks = cells = zeros = 0
    slopes = (1, 3, 5, 9)
    for p in range(10003, bound, 4):
        if not prime[p]:
            continue
        r = next((q for q in range(11, isqrt(p) + 1)
                  if prime[q] and (p-1) % (2*q) == 0
                  and prime[(p-1)//(2*q)]), None)
        if r is None:
            continue
        s = (p-1)//(2*r)
        if s <= r:
            continue

        def component(q):
            m = (p-1)//q
            return pow(2, m * pow(m, -1, q), p)

        a, u, v = (component(q) for q in (2, r, s))
        assert pow(u, r, p) == pow(v, s, p) == 1
        if u == 1 or v == 1:
            continue
        pairs += 1
        assert a*u*v % p == 2
        for w in [pow(u, x, p) for x in range(1, r)] + \
                 [pow(v, y, p) for y in range(1, s)]:
            assert all(pow(w, b*2*max(slopes), p) != 1 for b in slopes)
        values = [[sign(3*(1+pow(2, b*t, p)), p)
                   for t in range(1, p, 2)] for b in slopes]
        for size in range(1, len(slopes)+1):
            for subset in combinations(range(len(slopes)), size):
                masks += 1
                table = [[None]*s for _ in range(r)]
                for i, t in enumerate(range(1, p, 2)):
                    x, y = t % r, t % s
                    z = a*pow(u, x, p)*pow(v, y, p) % p
                    f = prod(values[j][i] for j in subset)
                    assert f == sign(prod(3*(1+pow(z, slopes[j], p))
                                          for j in subset), p)
                    table[x][y] = f
                    cells += 1
                    zeros += f == 0
                energy = sum(sum(c*d for c, d in zip(row, other))**2
                             for row in table for other in table)
                # The two ratios equal 1 on at most 1/r + 1/s of the draws.
                excess = energy - r*s*(r+s)
                assert excess <= 0 or excess**2 <= (
                    4*sum(slopes[j] for j in subset)*r*s)**2 * p
    assert pairs and zeros
    print("primes, products, entries, zeros:", pairs, masks, cells, zeros)


def rank():
    # A strict third-quarter odd square. Generate each d>1 dividing n once.
    factors = (3, 3, 5, 7, 11, 13, 17, 19)
    m = prod(factors)
    n = m*m
    assert n >> (n.bit_length()-3) == 6
    ds = [1]
    parents = []
    for q in sorted(set(factors)):
        start = 0
        for _ in range(2*factors.count(q)):
            stop = len(ds)
            for i in range(start, stop):
                ds.append(ds[i]*q)
                parents.append((i, q))
            start = stop
    assert len(set(ds)) == len(ds) == 3645 and ds[-1] == n
    lo, hi = isqrt(n//3)+1, isqrt(n//2)
    prime = primes_to(hi)
    basis = {}
    rows = neg = 0
    for p in range(lo, hi+1):
        if not prime[p] or p % 8 != 7:
            continue
        assert 2*p*p <= n < 3*p*p
        # The order of 2 divides the odd number (p-1)/2, so there are no zeros.
        assert pow(2, (p-1)//2, p) == 1
        xs = [2]
        bits = 0
        for k, (i, q) in enumerate(parents):
            y = pow(xs[i], q, p)
            xs.append(y)
            bit = sign(3*(1+y), p)
            assert bit in (-1, 1)
            bits |= (bit == -1) << k
        rows += 1
        neg += bits >> (len(parents)-1)
        assert xs[-1] == pow(2, n, p)
        while bits:
            pivot = bits.bit_length()-1
            if pivot not in basis:
                basis[pivot] = bits
                break
            bits ^= basis[pivot]
        if len(basis) == len(parents):
            break
    print("m, n, rows, final prime, full negatives, rank:",
          m, n, rows, p, neg, len(basis))
    assert len(basis) == len(parents)


if __name__ == "__main__":
    corners()
    rank()
