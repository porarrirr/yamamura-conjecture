"""Exact checks for odd-order-majority.md. Standard library, no zero assumptions."""
from math import gcd, prod


def factors(n):
    result = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            result[p] = result.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        result[n] = 1
    return result


def odd_order(x, r):
    h = r - 1
    while h % 2 == 0:
        h //= 2
    return pow(x, h, r) == 1


def finite(m):
    primes = factors(m)
    n = m*m
    rad = prod(primes)
    w = n // rad
    k = len(primes)
    # n/2 <= x, x ord_n(x) < 6n, so ord_n(x) < 12.
    hs = {j for j in range(1, 12) if w % j == 0}
    tags = set()
    bins = [0]*(k+1)
    for x in range((n+1)//2, 6*n):
        if gcd(x, n) != 1:
            continue
        for f in range(1, (6*n-1)//x + 1):
            if pow(x, f, n) == 1:
                break
        else:
            continue
        h = gcd(f, w)
        tag = (x % rad, h, x*h//n)
        assert tag not in tags and h in hs and tag[2] < 6
        tags.add(tag)
        bins[sum(odd_order(x, r) for r in primes)] += 1
    for s in range(k+1):
        for a, b in [(1, 1), (3, 2), (2, 1), (5, 1)]:
            lhs = 2**k * sum(bins[s:]) * a**s * b**(k-s)
            assert lhs <= (a+b)**k * rad * len(hs) * 6
    return len(tags)


def large():
    # All primes are 3 mod 4, so the local odd-order proportion is exactly 1/2.
    primes = [x for x in range(3, 3000, 4) if factors(x) == {x: 1}][:120]
    assert len(primes) == 120
    m = prod(primes)
    # Count all divisors h <= 1000 of m by an exact product expansion.
    hs = {1}
    for p in primes:
        hs |= {p*h for h in hs if p*h <= 1000}
    assert hs == {h for h in range(1, 1001) if m % h == 0}
    # s=80 and weights 2,1; count the relevant conductors independently.
    from math import comb
    selected = sum(comb(120, j)*2**j for j in range(80, 121))
    assert selected*2 > 3**120
    # C=2 and F<=1000 (e.g. x>=n/500). Bound by a fraction of m.
    upper = 2*len(hs)*3**120
    lower = 2**200
    print("large: bits(m), #h, selected, total, bound/m in ppm (rounded up)")
    print(m.bit_length(), len(hs), selected, 3**120, -(-upper*10**6//lower))
    assert upper < lower


def cost(m):
    """Sum the exact left side of (10), grouped by u, in two ways."""
    from fractions import Fraction
    fac = factors(m)
    table = {}

    def visit(i, d, rad):
        if i == len(fac):
            u = m // gcd(m, d//rad)
            table[u] = table.get(u, 0) + (m*m//d)*rad
            return
        r, a = list(fac.items())[i]
        visit(i+1, d, rad)
        for j in range(1, 2*a+1):
            visit(i+1, d*r**j, rad*r)

    visit(0, 1, 1)
    assert len(table) == prod(a+1 for a in fac.values())
    for u, value in table.items():
        local = Fraction(m*u)
        for r, a in fac.items():
            if u % r:
                local *= sum(Fraction(1, r**j) for j in range(a))
            elif u % r**a == 0:
                local *= 2
        assert local == value
        assert value <= m*u*(len(fac)+1)*2**len(factors(u))
    return len(table)


if __name__ == "__main__":
    print("roots, tags:", 99, sum(finite(m) for m in range(3, 201, 2)))
    large()
    print("cost groups:", sum(cost(m) for m in range(3, 20000, 2)))
