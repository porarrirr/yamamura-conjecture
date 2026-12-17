"""Finite checks for the arithmetic, common-root and jet calculations."""
from itertools import combinations_with_replacement
from math import comb

from sympy import ZZ, isprime, nextprime, primerange
from sympy.polys.galoistools import gf_diff, gf_gcd


def geometric_intersections():
    tests = nonempty = outside = 0
    maximum = (0,)
    for p in primerange(3, 61):
        for j in range(1, p):
            h = [pow(i, -1, p) for i in range(1, j+1)]
            rational = [x for x in range(1, p)
                        if sum(c*pow(x, i, p) for i, c in enumerate(h)) % p == 0]
            for a in range(2, p):
                w = [c*pow(a, i, p) % p for i, c in enumerate(h)]
                # galoistools uses highest coefficient first. Divide out X.
                g = gf_gcd(h[::-1], w[::-1], p, ZZ)
                repeated = gf_gcd(g, gf_diff(g, p, ZZ), p, ZZ)
                roots = len(g) - len(repeated)
                base = sum(a*x % p in rational for x in rational)
                assert base <= roots and roots**8 <= 5**8*j**7
                tests += 1
                nonempty += roots > 0
                outside += roots > base
                maximum = max(maximum, (roots, p, j, a))
    print(f"intersections {tests}, nonempty {nonempty}, beyond base {outside}, "
          f"maximum (roots,p,j,a) {maximum}")


def multiply(f, g, j, p):
    h = [0]*j
    for u, x in enumerate(f):
        if x:
            for v, y in enumerate(g[:j-u]):
                h[u+v] += x*y
    return [x % p for x in h]


def independent(rows, p):
    pivots = {}
    for row in rows:
        while True:
            idx = next((i for i, v in enumerate(row) if v), None)
            if idx is None:
                return False
            if idx not in pivots:
                inv = pow(row[idx], -1, p)
                pivots[idx] = [x*inv % p for x in row]
                break
            row = [(x-row[idx]*y) % p for x, y in zip(row, pivots[idx])]
    return True


def jets():
    tests = 0
    for p in (17, 47, 97, 193, 257):
        for a in sorted({2, 3, p-1, p//2, (p+1)//2}):
            for c in range(1, 5):
                size = comb(c+2, 2)
                for width in (1, 2, 5):
                    j = size*width + size*(size-1)//2
                    if j >= p:
                        continue
                    h = [0] + [pow(i, -1, p) for i in range(1, j)]
                    w = [x*pow(a, i, p) % p for i, x in enumerate(h)]
                    rows = []
                    y = [1] + [0]*(j-1)
                    for u in range(c+1):
                        z = y
                        for v in range(c+1-u):
                            rows.extend([0]*r + z[:j-r] for r in range(width))
                            z = multiply(z, w, j, p)
                        y = multiply(y, h, j, p)
                    assert len(rows) == width*size and independent(rows, p)
                    tests += 1
    print(f"full jet ranks {tests}")


def power_jets():
    """Include nested exponents. Their rational derivatives share some poles."""
    tests = largest = 0
    families = [(1, 2), (2, 3), (2, 4), (1, 2, 3), (2, 3, 5), (2, 4, 8), (1, 3, 4, 6)]
    for powers in families:
        for c in (1, 2):
            for width in (1, 2):
                size = comb(c+len(powers), c)
                j = 1 + size*(width-1) + sum(powers)*size*(size-1)//2
                p = int(nextprime(j))
                terms = {}
                for a in powers:
                    h = [0]*j
                    for i in range(1, (j-1)//a+1):
                        h[i*a] = pow(i, -1, p)
                    terms[a] = h
                rows = []
                for degree in range(c+1):
                    for indices in combinations_with_replacement(powers, degree):
                        z = [1] + [0]*(j-1)
                        for a in indices:
                            z = multiply(z, terms[a], j, p)
                        rows.extend([0]*r + z[:j-r] for r in range(width))
                assert len(rows) == width*size and independent(rows, p)
                largest = max(largest, j)
                tests += 1
    print(f"full power jet ranks {tests}, largest length {largest}")


def order_example():
    q = 11031521092850429
    r = (q-1)//4
    n = q**2
    assert q == 4*r + 1 and q < 2**64 and isprime(q) and isprime(r)
    assert n >> (n.bit_length()-3) == 6
    assert 2*r < q-1 and r**16 > 6**8*q**15
    print(f"q {q}, r {r}, n {n}, large order excluded")


if __name__ == "__main__":
    jets()
    power_jets()
    geometric_intersections()
    order_example()
