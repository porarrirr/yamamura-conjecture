"""Check the relative order weight and the harmonic divisibility input."""

from collections import Counter
from fractions import Fraction
from math import gcd, prod

from sympy import divisors, factorint, isprime, n_order, totient
from sympy.polys.galoistools import gf_gcd
from sympy.polys.domains import ZZ


def check_weights(limit):
    total = 0
    for d in range(3, limit + 1, 2):
        rad = prod(factorint(d))
        W = d // rad
        counts = Counter()
        for x in range(1, d):
            if gcd(x, d) != 1:
                continue
            F = int(n_order(x, d))
            if F % 2 == 0:
                continue
            g = int(n_order(x, rad))
            assert F % g == 0
            counts[x % rad, F // g] += 1
            total += 1
        for y in range(1, rad):
            if gcd(y, rad) != 1:
                continue
            g = int(n_order(y, rad))
            if g % 2 == 0:
                continue
            gamma = gcd(W, g)
            predicted = Fraction(0)
            observed = Fraction(0)
            for j in divisors(W // gamma):
                c = counts.pop((y, j), 0)
                assert c == gamma * int(totient(j))
                predicted += Fraction(int(totient(j)), j*j)
                observed += Fraction(c, g*j*j)
            assert observed == predicted * Fraction(gamma, g)
        assert not counts
    return total


def check_rows(limit):
    # For each H_b/X, find every nonzero root in all finite extensions
    # whose entire w-fibre also vanishes. The gcd of rows describes
    # the possible w-th powers. Test divisibility without factoring.
    shapes = positives = 0
    for p in range(3, limit + 1):
        if not isprime(p):
            continue
        for b in range(2, p):
            inv = [0] + [pow(i, -1, p) for i in range(1, b + 1)]
            for w in range(2, b+1):
                shapes += 1
                rows = [inv[i::w][::-1] for i in range(1, w+1)]
                M = rows[0]
                for row in rows[1:]:
                    M = gf_gcd(M, row, p, ZZ)
                    if len(M) == 1:
                        break
                if len(M) == 1:
                    continue
                positives += 1
                # Strip repeated factors before applying the degree bound.
                deriv = [c * (len(M)-1-i) % p for i, c in enumerate(M[:-1])]
                repeated = gf_gcd(M, deriv, p, ZZ)
                deg = len(M) - len(repeated)
                q, r = divmod(b, w)
                assert (w-r)*deg <= q-1 and r*deg <= q
                assert w*w*deg <= 2*b
                expanded = [0] * (w*(len(M)-1)+1)
                expanded[::w] = M
                assert gf_gcd(inv[:0:-1], expanded, p, ZZ) == expanded
    return shapes, positives


if __name__ == "__main__":
    print("odd-order units:", check_weights(501))
    print("row shapes and nonconstant gcds:", check_rows(127))
