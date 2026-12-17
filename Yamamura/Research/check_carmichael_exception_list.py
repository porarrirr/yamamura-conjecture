"""Independent checks for the inverse Carmichael search and order counts.

CPython 3.12, standard library. No primality or factorization oracle.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import gcd, lcm


@lru_cache(maxsize=150000)
def factor(n):
    assert n > 0
    out = []
    r = 2
    while r * r <= n:
        if n % r == 0:
            a = 0
            while n % r == 0:
                a += 1
                n //= r
            out.append((r, a))
        r = 3 if r == 2 else r + 2
    if n > 1:
        out.append((n, 1))
    return tuple(out)


def divisors(n):
    ds = [1]
    for r, a in factor(n):
        ds = [d * r**i for d in ds for i in range(a + 1)]
    return ds


def lam(n):
    assert n % 2
    return lcm(*(r**(a - 1) * (r - 1) for r, a in factor(n)))


def parameter(m):
    t, rem = divmod(lam(m * m), m)
    assert not rem
    return t


def enumerate_roots(X, Y, k):
    """Only prime bases in increasing order. Test exact parameter on output."""
    found = set()
    nodes = 0

    def visit(t, u, prev, left):
        nonlocal nodes
        nodes += 1
        if parameter(u) == t:
            assert u not in found
            found.add(u)
        if left and u * (prev + 1) <= X:
            for d in divisors(t * u):
                p = d + 1
                if p <= prev or p * u > X or factor(p) != ((p, 1),):
                    continue
                v = u * p
                while v <= X and t % (v // (u * p)) == 0:
                    assert t % parameter(v) == 0
                    visit(t, v, p, left - 1)
                    v *= p

    for t in range(1, Y + 1):
        visit(t, 1, 2, k)
    return found, nodes


def check_search(X, Y, k):
    seen, nodes = enumerate_roots(X, Y, k)
    target = set()
    for m in range(1, X + 1, 2):
        t = parameter(m)
        u = 1
        for p, a in factor(m):
            assert t * u % (p - 1) == 0
            u *= p**a
        assert u == m
        if t <= Y and len(factor(m)) <= k:
            target.add(m)
    assert seen == target
    print("search", X, Y, k, "roots", len(seen), "nodes", nodes,
          "by omega", sorted(Counter(len(factor(m)) for m in seen).items()),
          "largest", max(seen))


def check_weight(X, Y, k):
    # Check the unpruned Lean recurrence at weight 1/u.
    E = X.bit_length() - 1
    B = max(sum(Fraction(1, d) for d in divisors(n)) for n in range(1, X * Y + 1))
    seen = set()
    for t in range(1, Y + 1):
        level = {1}
        for _ in range(k):
            prev = sum(Fraction(1, u) for u in level)
            level |= {u * (d + 1)**a for u in level for d in divisors(t * u)
                      for a in range(1, E + 1) if u * (d + 1)**a <= X}
            assert sum(Fraction(1, u) for u in level) <= prev * (1 + B * E)
        seen.update(level)
    assert Fraction(len(seen), X) <= Y * (1 + E * B)**k
    exact, _ = enumerate_roots(X, Y, k)
    assert exact <= seen
    print("weights", X, Y, k, "unpruned", len(seen), "retained", len(exact))


def order(x, n):
    e = lam(n)
    for r, a in factor(e):
        for _ in range(a):
            if pow(x, e // r, n) != 1:
                break
            e //= r
    return e


def check_orders(X):
    # Check the order predicates, including p above the degree and all
    # endpoints of the three elementary bounds. No harmonic condition.
    blocks = pairs = high = 0
    for m in range(3, X + 1, 2):
        n = m * m
        tot = sum(gcd(x, n) == 1 for x in range(n))
        for d in divisors(n):
            if d == 1:
                continue
            D = n // d
            h = lam(d)
            phi = sum(gcd(x, d) == 1 for x in range(d))
            I = phi // h
            assert I * h == phi and lam(n) % h == 0 and lam(n) <= D * h
            assert tot % phi == 0 and (tot // phi * h) % lam(n) == 0
            groups = Counter(order(x, d) for x in range(1, d) if gcd(x, d) == 1)
            for f in divisors(h):
                assert sum(c for e, c in groups.items() if f % e == 0) <= I * f
            window = Counter()
            for p in range(2, n + 1):
                if factor(p) != ((p, 1),) or d % p == 0:
                    continue
                f = order(p, d)
                if p * f <= n and f < p:
                    window[f] += 1
            for f, M in window.items():
                assert M <= I * (f + D)
                assert M * (M + 1) * f <= 2 * I * (f**2 + n * D)
                assert M <= 2 * I * D or M**3 <= 8 * I**2 * n * D
                pairs += M * (M + 1) // 2
                blocks += 1
            for C in (2, 7):
                above = Counter()
                for x in range(n + 1, C * n + 1):
                    if gcd(x, d) == 1 and x * (f := order(x, d)) <= C * n:
                        above[f] += 1
                assert all(v <= I * C * D for v in above.values())
                high += sum(above.values())
    print("orders through root", X, "nonempty blocks", blocks,
          "unordered prime pairs", pairs, "above-degree hits", high)


if __name__ == "__main__":
    check_search(200_000, 120, 5)
    check_weight(300, 12, 4)
    check_orders(51)
