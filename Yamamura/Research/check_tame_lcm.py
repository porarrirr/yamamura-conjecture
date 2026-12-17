"""Exact checks of the local-order transfer and omitted-set inequality."""
from itertools import combinations, product
from math import gcd, lcm, prod


def subsets(s):
    for k in range(len(s) + 1):
        yield from map(frozenset, combinations(s, k))


def odd(a):
    return a // (a & -a)


def divisors(n):
    return [i for i in range(1, n + 1) if n % i == 0]


def order(x, n):
    a, k = x % n, 1
    while a != 1:
        a = a * x % n
        k += 1
    return k


def budget():
    # All possible odd local orders at these primes.
    s = (3, 5, 7, 11, 13, 17, 19, 23, 31, 43)
    sets = list(subsets(s))
    total = 0
    for values in product(*(divisors(odd(p - 1)) for p in s)):
        g = lcm(*values)
        f = dict(zip(s, values))
        fibres = {}
        for u in sets:
            j = lcm(*(f[p] for p in s if p not in u))
            a = frozenset(p for p in s if j % f[p])
            assert a <= u and g // j <= prod(f[p] for p in a)
            w = 2 ** len(u) * prod(p for p in s if p not in u)
            fibres[j] = fibres.get(j, 0) + w * (g // j)
            total += 1
        assert max(fibres.values()) <= prod(2 + p for p in s)
    print('subset terms', total)


def transfer():
    total = 0
    for m in range(3, 66, 2):
        n = m * m
        primes = [p for p in divisors(m)[1:] if len(divisors(p)) == 2]
        ds = divisors(n)[1:]
        for x in range(1, n):
            if gcd(x, n) > 1:
                continue
            big = odd(order(x, n))
            tame = {r: odd(order(x, r)) for r in primes}
            for d in ds:
                small = order(x, d)
                if small % 2 == 0:
                    continue
                b = n // d
                u = prod(r for r in primes if d % r)
                s = [r for r in primes if r * r <= b]
                g = lcm(*(tame[r] for r in s))
                j = lcm(*(tame[r] for r in s if d % r == 0))
                assert big % small == 0
                assert ((b // u) * (g // j)) % (big // small) == 0
                total += 1
    print('order transfers', total)


if __name__ == '__main__':
    budget()
    transfer()
