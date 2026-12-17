"""Exact checks for research/strategies/clipped-row-compression.md.

Run from the repository root with CPython 3.12, standard library only.
All polynomial lists start at the constant coefficient.
"""

from fractions import Fraction as Q
from math import comb, factorial, gcd, lcm, prod


def trim(f):
    while f and f[-1] == 0:
        f.pop()
    return f


def common_degree(rows, p):
    d = []
    for row in rows:
        g = [pow(x, -1, p) for x in row]
        while g:
            while len(d) >= len(g):
                j = len(d) - len(g)
                a = d[-1] * pow(g[-1], -1, p)
                for i, v in enumerate(g):
                    d[j + i] = (d[j + i] - a * v) % p
                trim(d)
            d, g = g, d
    return len(d) - 1


def select(rows, n):
    """Greedy independent rows, in input order, and absolute determinant."""
    pivots = {}
    chosen = []
    det = Q(1)
    for r, values in rows.items():
        v = values.copy()
        for j, w in pivots.items():
            a = v[j]
            if a:
                v = [x - a * y for x, y in zip(v, w)]
        if any(v):
            j = next(i for i, x in enumerate(v) if x)
            det *= v[j]
            pivots[j] = [x / v[j] for x in v]
            chosen.append(r)
        if len(chosen) == n:
            return chosen, abs(det)
    raise AssertionError("rank defect")


def compressed(b, t):
    u = (b + t - 1) // t
    if t + 1 > 2 * (b // t):
        return 1
    k = (u - 1) // (t + 1)
    h = 3 * k + 1
    delta = (h + 1) * t
    n = u + h
    middle = range(h, u - 1)
    sides = [j for j in range(n) if j not in middle]
    m = len(middle)
    assert m + len(sides) == n and len(sides) == 2 * h + 1
    rows = {
        r: [Q(1, r + j*t) if 1 <= r + j*t <= b else Q(0) for j in range(n)]
        for r in range(t, -t*h, -1)
    }
    chosen, full_det = select(rows, n)
    base = chosen[:m]
    assert base == list(range(t, t - m, -1))
    _, central_det = select({r: [rows[r][j] for j in middle] for r in base}, m) if m else ([], Q(1))
    small = {}
    factor = Q(1)
    for r in chosen[m:]:
        nodes = base + [r]
        weights = {
            i: Q(prod(i + j*t for j in middle), prod(i - v for v in nodes if i != v))
            for i in nodes
        }
        factor *= weights[r]
        v = [sum(weights[i] * rows[i][j] for i in nodes) for j in range(n)]
        assert all(v[j] == 0 for j in middle)
        small[r] = [v[j] for j in sides]
    _, small_det = select(small, len(sides))
    assert small_det * central_det == abs(factor) * full_det
    part = factorial(delta)
    while (g := gcd(part, t)) != 1:
        # Accumulate the part of delta! supported on primes dividing t.
        part //= g
    d0 = lcm(*range(1, delta + 1)) * (factorial(delta) // part)
    length = min(b, delta)
    d1 = lcm(*range(1, length + 1))**2 * comb(b, length)
    assert all((x * d0 * d1).denominator == 1 for v in small.values() for x in v)
    c = small_det * (d0 * d1)**len(sides)
    assert c.denominator == 1 and c > 0
    return int(c)


def verify_matrices():
    primes = [p for p in range(2, 200) if all(p % a for a in range(2, p))]
    count = 0
    examples = []
    for t in (3, 5, 7, 9):
        for b in range(t, 56):
            c = compressed(b, t)
            rows = [range(i, b + 1, t) for i in range(1, t + 1)]
            for p in primes:
                if p > b:
                    d = common_degree(rows, p)
                    assert c % p**d == 0
                    count += 1
                    if d:
                        examples.append((b, t, p, d))
    assert (10, 3, 11, 1) in examples
    print("matrix comparisons", count, "positive degrees", examples)


def primitive(row):
    scale = lcm(*row)
    return [scale // i for i in row]


def resultant(a, b):
    """Absolute integer resultant using primitive pseudo-remainders."""
    if len(a) < len(b):
        return resultant(b, a)
    m, n = len(a) - 1, len(b) - 1
    if n == 0:
        return abs(b[0])**m
    c = b[-1]
    r = a.copy()
    steps = 0
    while len(r) >= len(b):
        top = r[-1]
        shift = len(r) - len(b)
        r = [x * c for x in r]
        for i, x in enumerate(b):
            r[i + shift] -= x * top
        steps += 1
        trim(r)
    if not r:
        return 0
    # At a root of b the pseudo-remainder equals c^steps times a.
    v = gcd(*r)
    k = len(r) - 1
    value = resultant(b, [x // v for x in r]) * v**n
    exp = m - k - steps * n
    if exp >= 0:
        return value * abs(c)**exp
    quotient, remainder = divmod(value, abs(c)**(-exp))
    assert remainder == 0
    return quotient


def obstruction(b, w):
    if w == 1:
        f = primitive(range(1, b + 1))
        z = resultant(f, f[::-1])
    else:
        f = primitive(range(1, b + 1, w))
        z = gcd(*(resultant(f, primitive(range(i, b + 1, w))) for i in (2, 3)))
    assert z
    small = lcm(*range(1, b + 1))
    while (g := gcd(z, small)) > 1:
        z //= g
    return z


def verify_powers():
    print("B  triples  divisions  max_bits")
    for r in range(5):
        B = 3**r
        triples = divisions = max_bits = 0
        for j in range(r + 1):
            w = 3**j
            D = 3**(17 - r - j)
            assert D > B*w + 1 and (2*D - 1)**2 > 3**17
            for a in range(2, 2*B + 1, 2):
                if j and a % 3 == 0:
                    continue
                b = B*w // a
                assert (B*w*D) // (a*D + 1) == b == (B*w*D) // (a*D - 1)
                if b < 2 or w*(w + 1) > 2*b:
                    break
                z = obstruction(b, w)
                max_bits = max(max_bits, z.bit_length())
                for sign in ((-1,) if j == 0 else (-1, 1)):
                    triples += 1
                    d = D
                    while (p := a*d + sign) <= z:
                        divisions += 1
                        assert z % p, (r, j, a, sign, p)
                        d *= 3
        print(B, triples, divisions, max_bits, flush=True)


if __name__ == "__main__":
    verify_matrices()
    verify_powers()
