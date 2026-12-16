"""Exact finite checks for adaptive-two-factor-band2.md (standard Python)."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import isqrt


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def sign(value, p):
    z = pow(value, (p - 1) // 2, p)
    assert z in (0, 1, p - 1)
    return -1 if z == p - 1 else z


def rows(r, s, p):
    """All exponent rows for h=2 and m odd, including exponent zero."""
    assert p - 1 == 2 * r * s
    b, g = (pow(2, d * pow(d, -1, (p - 1) // d), p) for d in (2*s, 2*r))
    assert b != 1 and pow(b, r, p) == 1
    assert g != 1 and pow(g, s, p) == 1
    a = pow(2, r*s, p)
    return [[sign(3 * (1 + a * pow(b, x, p) * pow(g, y, p)), p)
             for y in range(s)] for x in range(r)]


def graph():
    table = {}
    crt = inner = zero = 0
    for r in range(17, 44):
        for s in range(47, 451):
            p = 1 + 2*r*s
            if not (2*p <= 154**2 and (21*154)**2 < 1200*p):
                continue
            if not all(map(is_prime, (r, s, p))):
                continue
            if any(pow(2, (p-1)//d, p) == 1 for d in (r, s)):
                continue
            f = rows(r, s, p)
            table[r, s] = f
            for m in range(1, p-1, 2):
                assert f[m*m % r][m*m % s] == sign(3 * (1 + pow(2, m*m, p)), p)
                crt += 1
            for row in f:
                assert row.count(0) <= 1
                zero += row.count(0)
            for a, b in combinations(f, 2):
                corr = sum(x*y for x, y in zip(a, b))
                assert corr*corr <= 9*p
                inner += 1
    assert len(table) == 13 and zero > 0
    print(f"{len(table)} edges, {crt} CRT values, {inner} inner products, {zero} zeros")
    return table


def trace(m, table, cutoff):
    """Run the actual sign rules with two finite substitutes for P^(-.01)."""
    rows_used = {r for r, s in table}
    allowed = {s: set(range(s)) for r, s in table}
    records = []
    while True:
        big = {s for s in allowed if len(allowed[s]) > cutoff*s}
        if 2 * sum(s in big for r, s in table) <= len(table):
            violations = {s for s in allowed if s not in big and m*m % s not in allowed[s]}
            hits = {(r, s) for (r, s), f in table.items() if f[m*m % r][m*m % s] < 0}
            assert violations <= {s for r, s in hits}
            return "S", len(records)
        blocked = {}
        for r in sorted(rows_used):
            neighbors = {s for i, s in table if i == r and s in big}
            if 4*len(neighbors)*len(rows_used) < len(table):
                continue
            ineffective = Counter()
            updates = {}
            for s in neighbors:
                f, B = table[r, s], allowed[s]
                for x in range(r):
                    kept = {y for y in B if f[x][y] >= 0}
                    if 4*len(kept) > 3*len(B):
                        ineffective[x] += 1
                    if x == m*m % r:
                        updates[s] = kept
            blocked[r] = {x for x in ineffective if 2*ineffective[x] > len(neighbors)}
            if m*m % r not in blocked[r]:
                assert 2*sum(4*len(updates[s]) <= 3*len(allowed[s])
                             for s in neighbors) >= len(neighbors)
                allowed.update(updates)
                records.append((r, m*m % r))
                assert len(records) == len(set(records))
                break
        else:
            assert blocked and all(m*m % r in bad for r, bad in blocked.items())
            return "R", len(records)


def collision_check():
    """Check both sides of the larger-sieve count with missing restrictions."""
    mods = [5, 7, 11, 13, 17, 19]
    for d in range(1, 6):
        for bound in range(20, 501, 10):
            vals = [m for m in range(bound) if 2*sum(m % q < d for q in mods) >= len(mods)]
            M, N = len(vals), len(mods)
            energy = sum(sum(m % q == x for m in vals)**2 for q in mods for x in range(d))
            assert M*M*N <= 4*d*energy
            power = 0
            while min(mods)**(power+1) < bound:
                power += 1
            assert energy <= M*N + M*(M-1)*power
    print("245 larger-sieve collision counts")


def main():
    table = graph()
    # Only m=155,157,159,161 lie in the indicated common Band-2 interval.
    # The other paths exercise the residue algorithm without a band assertion.
    for cutoff in (Fraction(3, 4), Fraction(1, 10)):
        paths = [trace(m, table, cutoff) for m in range(1, 513, 2)]
        print(cutoff, dict(Counter(s for s, _ in paths)), "max records", max(n for _, n in paths))
    for m in range(155, 162, 2):
        witnesses = [1+2*r*s for (r, s), f in table.items() if f[m*m % r][m*m % s] < 0]
        assert witnesses
        print(m, len(witnesses), "negative tests")
    collision_check()


if __name__ == "__main__":
    main()
