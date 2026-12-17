"""Exact checks for overlapping-cauchy-rows.md. Python standard library only."""

from collections import defaultdict


def primes(n):
    for p in range(2, n + 1):
        if all(p % i for i in range(2, p) if i * i <= p):
            yield p


def value(b, p, x):
    return (1 + sum(pow(x, j, p) * pow(j, -1, p) for j in range(1, b + 1))) % p


def row(a, t, u, y, p, lo=0):
    return sum(pow(y, j, p) * pow(a + j * t, -1, p)
               for j in range(lo, lo + u)) % p


def check_rows():
    """Both clipped intervals. All split fibres for the stated b,t,p."""
    counts = [0] * 4
    for p in primes(47):
        for t in range(2, min(p, 10)):
            if (p - 1) % t:
                continue
            fibres = defaultdict(list)
            for x in range(1, p):
                fibres[pow(x, t, p)].append(x)
            for b in range(t, p):
                v, s = divmod(b, t)
                for y, xs in fibres.items():
                    assert len(xs) == t
                    terms = [value(b, p, x) for x in xs]
                    counts[0] += 1
                    counts[1] += terms.count(0)
                    for a in range(1, t):
                        u = v + int(a <= s)
                        rhs = sum(z * pow(x, -a, p) for x, z in zip(xs, terms))
                        assert (t * row(a, t, u, y, p) - rhs) % p == 0
                        counts[2] += 1
                        for k in range(u):
                            z = a - k * t
                            diff = row(z, t, u, y, p) - pow(y, k, p) * row(a, t, u, y, p)
                            correction = row(z, t, k, y, p) - row(z, t, k, y, p, u)
                            assert (diff - correction) % p == 0
                            counts[3] += 1
    print("fibres, zeros, Fourier identities, shifts", *counts)


def check_square_contacts():
    """The full t^2-th roots for actual constant 1 in three split examples."""
    for t, p in [(5, 751), (7, 197), (9, 163)]:
        assert p in primes(p) and (p - 1) % (t * t) == 0
        nonzero = defaultdict(int)
        for x in range(1, p):
            if pow(x, t*t, p) == 1:
                nonzero[pow(x, t, p)] += int(value(t*t, p, x) != 0)
        assert len(nonzero) == t
        print("t, p, nonzero at parent 1, other counts", t, p, nonzero.pop(1),
              sorted(nonzero.values()))


def determinant(matrix, mod):
    """Direct determinant by expansion over column subsets, valid over rings."""
    table = {0: 1}
    for row_ in matrix:
        out = defaultdict(int)
        for mask, partial in table.items():
            for j, entry in enumerate(row_):
                bit = 1 << j
                if not mask & bit:
                    sign = (-1) ** ((mask >> j).bit_count())
                    out[mask | bit] += sign * entry * partial
        table = {key: z % mod for key, z in out.items()}
    return table[(1 << len(matrix)) - 1]


def unit_block(matrix, width, p):
    """Remove unit pivots from the high rows and compare determinants modulo p^2."""
    n, mod = len(matrix), p**2
    want = determinant(matrix, mod)
    block = matrix[width:] + matrix[:width]
    swaps = 0
    factor = (-1) ** (width * (n-width))
    for j in range(width):
        pivot = next(i for i in range(j, n-width) if block[i][j] % p)
        if pivot != j:
            block[j], block[pivot] = block[pivot], block[j]
            factor *= -1
            swaps += 1
        z = block[j][j]
        factor = factor * z % mod
        inv = pow(z, -1, mod)
        for i in range(j+1, n):
            ratio = block[i][j] * inv % mod
            block[i] = [(a-ratio*b) % mod for a, b in zip(block[i], block[j])]
    rest = [r[width:] for r in block[width:]]
    recovered = factor * determinant(rest, mod) % mod
    assert factor % p and recovered == want
    return recovered, swaps


def multiplication(q, y, mod, c=1):
    matrix = [[c * int(i == j) for j in range(q)] for i in range(q)]
    for col in range(q):
        for d in range(1, q*q + 1):
            k, i = divmod(d + col, q)
            matrix[i][col] += pow(y, k, mod) * pow(d, -1, mod)
            matrix[i][col] %= mod
    return matrix


def check_blocks():
    """Check the high submatrix and take unit pivots modulo p^2."""
    trials = singular = swaps = 0
    for q, p in [(5, 751), (7, 197), (9, 163)]:
        s = (q - 3) // 2
        mod = p**2
        for root in range(1, p):
            if pow(root, q, p) != 1:
                continue
            y = pow(root, p, mod)
            assert pow(y, q, mod) == 1
            matrix = multiplication(q, y, mod)
            for a in range(1, q - s):
                for i in range(s + 1):
                    assert matrix[a+s][s-i] == row(a+i, q, q, y, mod)
            det, count = unit_block(matrix, s+1, p)
            trials += 1
            singular += int(det % p == 0)
            swaps += count
    print("binomial tests, singular mod p, pivot swaps", trials, singular, swaps)


def check_pair():
    """Compare the two compressed determinants with actual products over roots."""
    from math import gcd, lcm

    # Final example is a change of constant, from simultaneous-norm-contact.md.
    for q, p, shift in [(3, 1531, 0), (3, 9649, 0), (5, 751, 0),
                        (7, 197, 0), (9, 163, 0), (15, 1801, 0), (5, 151, -88)]:
        assert p in primes(p) and (p-1) % (q*q) == 0
        s, mod = (q-3)//2, p**2
        scale = lcm(*range(1, q*q+1)) % mod
        roots = [pow(t, p, mod) for t in range(1, p) if pow(t, q*q, p) == 1]
        assert len(roots) == q*q and all(pow(t, q*q, mod) == 1 for t in roots)
        parents = {pow(t, q, mod) for t in roots}
        assert len(parents) == q
        # In the lower quotient T^(q-1) is minus the sum of the earlier basis terms.
        full = multiplication(q, 1, mod, 1+shift)
        lower = [[(a-b) % mod for a, b in zip(r[:-1], full[-1][:-1])] for r in full[:-1]]
        lo = unit_block(lower, s, p)[0] * pow(scale, q-1, mod) % mod
        def order(x):
            return next(d for d in range(1, q*q+1) if pow(x, d, mod) == 1)

        by_parent = defaultdict(lambda: 1)
        by_order = defaultdict(lambda: 1)
        hi = 1
        for y in parents - {1}:
            mat = multiplication(q, y, mod, 1+shift)
            u = unit_block(mat, s+1, p)[0] * pow(scale, q, mod) % mod
            hi = hi * u % mod
            d = order(y)
            by_parent[d] = by_parent[d] * u % mod
        direct = [1, 1]
        for t in roots:
            if t == 1:
                continue
            i = int(t not in parents)
            u = scale * (value(q*q, mod, t) + shift) % mod
            direct[i] = direct[i] * u % mod
            e = order(t)
            by_order[e] = by_order[e] * u % mod
        assert [lo, hi] == direct
        grouped = defaultdict(lambda: 1)
        for e, z in by_order.items():
            d = e // gcd(e, q)
            grouped[d] = grouped[d] * z % mod
        assert grouped.pop(1) == lo and grouped == by_parent
        if q in (9, 15):
            print("conductor residues", sorted(by_order.items()), "groups", sorted(grouped.items()))
        assert lo and hi  # Both valuations are strictly below 2.
        if p == 9649:
            assert determinant(full, mod) % p == 0 and lo % p != 0
        if shift:
            assert lo % p == hi % p == 0
            assert pow((lo//p)*(hi//p), (p-1)//2, p) == 1
        print("q, p, shift, scaled resultants mod p^2", q, p, shift, lo, hi)


def matrix_rank(rows, p):
    """Row reduction over the prime field."""
    pivots = {}
    for v in rows:
        for j, x in enumerate(v):
            if not x:
                continue
            if j not in pivots:
                inv = pow(x, -1, p)
                pivots[j] = [a * inv % p for a in v]
                break
            for i in range(j, len(v)):
                v[i] = (v[i] - x * pivots[j][i]) % p
    return len(pivots)


def gcd_degree(a, b, p):
    """Polynomials stored in ascending order."""
    while b:
        inv = pow(b[-1], -1, p)
        while len(a) >= len(b):
            m = a[-1]*inv % p
            start = len(a) - len(b)
            for j, x in enumerate(b):
                a[start+j] = (a[start+j] - m*x) % p
            while a and a[-1] == 0:
                a.pop()
        a, b = b, a
    return len(a) - 1


def check_small_characteristic():
    """Compare the integral matrix with the digit formula, including p | q."""
    from math import lcm

    tested = ramified = short = singular = ramified_singular = 0
    for q in [*range(2, 26), 33]:
        scale = lcm(*range(1, q*q+1))
        coeff = [scale] + [scale//j for j in range(1, q*q+1)]
        for p in primes(q*q):
            h = q
            while h % p == 0:
                h //= p
            mult = q//h
            power = 1
            while power*p <= q*q:
                power *= p
            t = q*q//power
            assert 0 < t < h or (t == h*h and p > h*h)
            for y in sorted({1, p-1, 2 % p} - {0}):
                # Form the integral matrix without using the leading digit.
                v = [0]*q
                for j, z in enumerate(coeff):
                    if z % p:
                        v[j % q] = (v[j % q] + z * pow(y, j//q, p)) % p
                columns = []
                for _ in range(q):
                    columns.append(v)
                    v = [v[-1]*y % p] + v[:-1]
                rank = matrix_rank(columns, p)
                # y^(p^(e-a)) = y in the prime field.
                divisor = [p-y] + [0]*(h-1) + [1]
                digit = [0] + [pow(j, -1, p) for j in range(1, t+1)]
                assert rank == mult * (h - gcd_degree(divisor, digit, p))
                if t < h:
                    assert rank >= mult * max(h-t+1, (t+1)//2)
                else:
                    assert rank >= mult and rank**3 >= q*q
                assert 3*rank >= q or rank**3 >= q*q
                tested += 1
                ramified += int(mult > 1)
                short += int(t < h)
                singular += int(rank < q)
                ramified_singular += int(mult > 1 and rank < q)
    print("integral tests, p | q, short, singular, singular with p | q",
          tested, ramified, short, singular, ramified_singular)


def budget(q, r, h, w, k, a):
    m = h*h
    assert 2 <= h and 0 < w < q and 0 < k <= m <= q and a > 0
    surplus = (m*a - k*a - 8*w*h*m, (w-r-2*(h-1))*q - m*a,
               q*q - w*q - m*a, k*(q-w) - a - 2*w*q)
    assert surplus[0] > 0 and surplus[1] >= 0 and min(surplus[2:]) > 0
    return surplus


def check_budgets():
    for k in range(2, 4097):
        budget(19456*k**3, 9*k**2-16*k+2, 8*k, 18*k**2, 37*k**2, 2736*k**3)
    print("power substitution", 4095)
    print("threshold surpluses", *budget(1284239, 101, 28, 253, 507, 160401))


if __name__ == "__main__":
    check_rows()
    check_square_contacts()
    check_blocks()
    check_pair()
    check_small_characteristic()
    check_budgets()
