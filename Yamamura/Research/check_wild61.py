"""61-adic conductor valuations and square class. Python 3.12, python-flint 0.9."""
from math import comb, isqrt, lcm, prod
import sys
from flint import fmpz, fmpz_poly, nmod_poly

p = 61
x = nmod_poly([0, 1], p)
D59 = 187123 * 14421466756460791
# (leading digit, residue) -> (largest depth, number of zero prefixes)
COUNTS = {
    (3, 42): (1, 1), (4, 16): (6, 24), (5, 22): (3, 4),
    (10, 1): (2, 3), (13, 12): (1, 1), (15, 12): (1, 1),
    (15, 13): (4, 4), (18, 47): (2, 2), (24, 9): (87, 506),
    (26, 16): (6, 11), (27, 13): (2, 2), (34, 34): (33, 384),
    (38, 58): (12, 32), (45, 12): (1, 1), (50, 1): (1, 1),
    (53, 20): (2, 3), (60, 1): (3, 9),
}


def order(g):
    """Return the exact odd order, or zero for an even order."""
    n = p**g.degree()-1
    n //= n & -n
    if x.pow_mod(n, g) != 1:
        return 0
    fac = fmpz(n).factor()
    assert prod(l**a for l, a in fac) == n and all(l.is_prime() for l, _ in fac)
    for l, _ in fac:
        l = int(l)
        while n % l == 0 and x.pow_mod(n//l, g) == 1:
            n //= l
    return n


def linear_table(b, r, d):
    """Interpolate the full blocks in the binomial basis, then test every edge."""
    depth, count = COUNTS[b, r]
    h = depth+1
    mod = p**h
    z = pow(r, mod, mod)
    assert z % p == r and pow(z, p, mod) == z and pow(z, d, mod) == 1
    vals = [sum(pow(z, j, mod)*pow(p*i+j, -1, mod)
                for j in range(1, p)) % mod for i in range(h)]
    dif = []
    while vals:
        dif.append(vals[0])
        vals = [(v-u) % mod for u, v in zip(vals, vals[1:])]
    assert all(c % p**j == 0 for j, c in enumerate(dif))
    if r == 1:
        pol = [0]+dif
    else:
        pol = [0]*(h+1)
        for j in reversed(range(h)):
            pol[j] = (dif[j]-z*pol[j+1])*pow(z-1, -1, mod) % mod

    def blocks(n):
        return (pow(z, n, mod)*sum(c*comb(n, j) for j, c in enumerate(pol))-pol[0]) % mod

    # Independently sum the defining fractions, including two blocks beyond the grid.
    direct = 0
    for i in range(1, h+3):
        direct += sum(pow(z, j, mod)*pow(j, -1, mod) for j in range(p*(i-1)+1, p*i))
        assert direct % mod == blocks(i)
    start = sum(pow(z, j, mod)*pow(j, -1, mod) for j in range(1, b+1)) % mod
    assert start % p == 0
    current = [(b, start//p)]
    tree = {}
    for k in range(1, depth+1):
        assert current
        following = []
        for n, carry in current:
            # A completed tame square must never still be a zero prefix.
            assert not (n % p and isqrt(n)**2 == n and isqrt(n) % d == 0)
            u = (carry+blocks(n)) % (mod//p**k)
            w = pow(z, n, mod)
            row = []
            for i in range(p):
                if i:
                    w = w*z % mod
                    u = (u+w*pow(p*n+i, -1, mod)) % (mod//p**k)
                row.append(u % p)
                if u % p == 0:
                    following.append((p*n+i, u//p))
            tree[n] = row
        current = following
    assert not current and len(tree) == count
    return tree


def nonlinear_units(g, b):
    """Lift in the unramified quotient modulo p^2, return the 61 norm residues."""
    f = g.degree()
    mod = p*p
    G = nmod_poly([int(v) for v in g.coeffs()], mod)
    X = nmod_poly([0, 1], mod)
    z = X.pow_mod(p**f, G)
    assert z.pow_mod(p**f, G) == z
    y = z.pow_mod(p, G)

    def harmonic(w, n):
        t = nmod_poly([1], mod)
        s = nmod_poly([], mod)
        for j in range(1, n+1):
            t = t*w % G
            s += t*pow(j, -1, mod)
        return s

    s = harmonic(y, b)
    t = nmod_poly([1], mod)
    block = harmonic(z, p-1)*p
    for _ in range(b):
        s += t*block % G
        t = t*y % G
    units = []
    for i in range(p):
        if i:
            t = t*z % G
            s += t*(p*pow(i, -1, p))
        assert all(int(v) % p == 0 for v in s.coeffs())
        u = nmod_poly([int(v)//p for v in s.coeffs()], p)
        units.append(int(g.resultant(u)))
    assert all(units)
    return units


def catalogue():
    tables = {}
    seen = set()
    nonlinear = 0
    boundaries = []
    for b in range(1, p):
        h = nmod_poly([0]+[pow(i, -1, p) for i in range(1, b+1)], p)
        c, factors = (h//x).factor()
        check = nmod_poly([int(c)], p)
        rows = []
        maximum = 0
        for g, mult in factors:
            check *= g**mult
            f = g.degree()
            # Irreducibility test, independent of the factorization routine.
            assert x.pow_mod(p**f, g) == x % g
            for l, _ in fmpz(f).factor():
                assert g.gcd(x.pow_mod(p**(f//int(l)), g)-x) == 1
            d = order(g)
            if not d:
                continue
            if f == 1:
                r = -int(g[0]) % p
                seen.add((b, r))
                data = linear_table(b, r, d)
                maximum += COUNTS[b, r][0]
                if d != 1:
                    for prefix, row in data.items():
                        for j, u in enumerate(row):
                            n = prefix*p+j
                            if n % p and isqrt(n)**2 == n and isqrt(n) % d == 0:
                                boundaries.append((b, r, isqrt(n), u))
            else:
                assert not any(n % d == 0 and (n == b or n//p == b)
                               for n in (m*m for m in range(1, p, 2)))
                data = nonlinear_units(g, b)
                nonlinear += 1
                maximum += f
                if f % 2 and d % 3 and d % 5:
                    assert (b, f, d) == (59, 13, D59)
                if len(fmpz(d).factor()) == 1:
                    assert (b, d) in {(23, 31), (60, 31), (60, 1861)}
            rows.append((d, g, data))
        assert check*x == h
        assert maximum <= 87 and (maximum < 87 or b == 24)
        tables[b] = h, rows
    assert boundaries == [(3, 42, 15, 38)]
    assert seen == set(COUNTS) and nonlinear == 28
    assert fmpz(187123).is_prime() and fmpz(14421466756460791).is_prime()
    return tables


def evaluate(m, tables):
    """Return v_61(W), Legendre symbol of its unit and (tame order, total depth)."""
    assert m >= 3 and m % 2
    n = m*m
    t = n
    while t % p == 0:
        t //= p
    wild = n//t
    if n < p:
        h = nmod_poly([1]+[pow(i, -1, p) for i in range(1, n+1)], p)
        u = nmod_poly([1]*n, p).resultant(h)
        assert u != 0
        return 0, int(fmpz(int(u)).jacobi(p)), {}
    digits = []
    a = t
    while a:
        a, j = divmod(a, p)
        digits.append(j)
    digits.reverse()
    b = digits[0]
    h, rows = tables[b]
    cut = nmod_poly([1], p)
    val, unit = 0, 1
    by_order = {}
    for d, g, data in rows:
        if t % d or (d == 1 and wild == 1):
            continue
        if g.degree() == 1:
            prefix = b
            for k, j in enumerate(digits[1:], start=1):
                u = data[prefix][j]
                if u:
                    break
                prefix = prefix*p+j
            else:
                raise AssertionError("a live prefix ended at a tame square")
            if wild == 1 and k == len(digits)-1:
                # The constant p^e survives at the final digit.
                assert m == 15 and u == 38
                u += 1
        else:
            k = 1
            u = data[digits[1]]
        by_order[d] = by_order.get(d, 0)+k*g.degree()
        val += (wild-int(d == 1))*k*g.degree()
        if d != 1:
            cut *= g
            unit = unit*u % p
    # Res(((X^t-1)/(X-1))/cut, h), evaluated using the smaller polynomial.
    a = ((x.pow_mod(t, (x-1)*cut*h)-1)//(x-1))//cut
    degree = t-1-cut.degree()
    assert a and a.degree() <= degree
    unit *= (-1)**((degree*h.degree()) % 2)*pow(int(h.leading_coefficient()),
                                                degree-a.degree(), p)*int(h.resultant(a))
    assert unit % p and val <= 87*wild
    assert m % 3 == 0 or m % 5 == 0 or (val % 2 == int(b == 59 and m % D59 == 0))
    return val, int(fmpz(unit).jacobi(p)), by_order


def direct(m):
    # Independent check modulo p^4 by the complete integer resultant.
    n, mod = m*m, p**4
    P = 1
    while P*p <= n:
        P *= p
    v = [P % mod]
    for i in range(1, n+1):
        t = P
        while i % p == 0:
            i //= p
            t //= p
        v.append(t*pow(i, -1, mod) % mod)
    w = fmpz_poly([1]*n).resultant(fmpz_poly(v))
    assert w != 0
    a = 0
    while w % p == 0:
        w //= p
        a += 1
    assert a < 4
    return a, int(w.jacobi(p))


def quarter(n):
    M = 1 << (n.bit_length()-1)
    return 6*M <= 4*n < 7*M


def digits_len(n):
    k = 0
    while n:
        n //= p
        k += 1
    return k


def spectrum(tables):
    # Construct the asserted pairs in the strict dyadic quarter for a = 0 and 2.
    H = 6440046795
    cases = {0: 1, 2: 31, 4: 1861, 6: 31*1861, 14: H, 18: H*1861}
    rows = tables[60][1]
    assert sorted((d, g.degree()) for d, g, _ in rows) == [
        (1, 1), (31, 2), (1861, 4), (H, 6), (H, 6)]
    for b in (10, 50):
        assert [d for d, g, data in tables[b][1]] == [1]
    assert [d for d, g, data in tables[24][1]] == [5]
    assert [(d, g.degree()) for d, g, data in tables[59][1]] == [(D59, 13)]
    neg_counts = {1: [0, 29, 30, 25, 25, 25], 2: [0, 2, 3, 3, 1, 2], 3: [0, 0, 2, 2, 0, 2]}
    second = {1: set(range(p))-{0, 10, 50, 60}, 2: {0, 10, 50, 60}, 3: {0, 60}}

    def period(b):
        # A multiple of the period for t, including non-squarefree factors.
        return p*lcm(*(p**g.degree()-1 for g, e in tables[b][0].factor()[1]))

    def realize(prefix, residue, modulus, a, val):
        assert residue % 2 and residue % p and modulus % (2*p) == 0
        scale = p**(a//2)
        for j in range(digits_len(prefix)+2*digits_len(modulus)+4,
                       digits_len(prefix)+2*digits_len(modulus)+204):
            lo = prefix*p**j
            m = isqrt(lo)+1
            m += (residue-m) % modulus
            if m*m >= lo+p**j or not quarter((m*scale)**2):
                continue
            v, sign, _ = evaluate(m*scale, tables)
            assert v == val
            return v, sign
        raise AssertionError("no example in search interval")

    sums = [0]
    for j in range(1, p):
        sums.append((sums[-1]+pow(9, j, p)*pow(j, -1, p)) % p)
    assert len(set(sums)) == 42
    five = tables[24][1][0][2]
    for a in (0, 2):
        pairs = set()
        P = p**a
        for r in (1, 7):
            pairs.add(realize(3, r, 60*p, a, 0))
        for k in range(1, 88):
            n = min(n for n in five if digits_len(n) == k)
            for sign in (-1, 1):
                j = next(j for j, w in enumerate(five[n]) if fmpz(w).jacobi(p) == sign)
                pairs.add(realize(p*n+j, 5, period(24), a, k*P))
        assert len(pairs) == 176
        if a:
            one = next(data for d, g, data in rows if d == 1)
            for col, (h, r) in enumerate(cases.items()):
                active = [(g, data) for d, g, data in rows if d > 1 and r*r % d == 0]
                assert sum(g.degree() for g, data in active) == h
                for k in (1, 2, 3):
                    outcomes, possible, negative = {}, set(), set()
                    for n, row in one.items():
                        if digits_len(n) != k:
                            continue
                        for j, w in enumerate(row):
                            if not w:
                                continue
                            digit = (p*n+j)//p**(k-1) % p
                            sign = prod(-int(fmpz(data[digit]).jacobi(p))
                                        for g, data in active)
                            outcomes[sign] = p*n+j
                            possible.add(digit)
                            if sign == -1:
                                negative.add(digit)
                    assert possible == second[k] and len(negative) == neg_counts[k][col]
                    expected = {1} if h == 0 else {-1, 1}
                    if k == 3:
                        expected = {1 if h in (0, 2, 14) else -1}
                    assert set(outcomes) == expected
                    for sign, prefix in outcomes.items():
                        pair = realize(prefix, r, 2*p*H*1861, a, P*h+(P-1)*k)
                        assert pair[1] == sign
                        pairs.add(pair)
            for k in (1, 2):
                n, row = next((n, row) for n, row in tables[10][1][0][2].items()
                              if digits_len(n) == k)
                j = next(j for j, w in enumerate(row) if w)
                for u in (1, 3):
                    pair = realize(p*n+j, u, period(10), a, (P-1)*k)
                    assert pair[1] == (1 if u == 1 else -1)
                    pairs.add(pair)
            assert len(pairs) == 206
        print("attained pairs, a =", a, "count", len(pairs))


def checks(tables):
    print("linear trees", len(COUNTS), "live prefixes", sum(c for _, c in COUNTS.values()))
    print("nonlinear orbits", sum(g.degree() > 1 for h, rows in tables.values()
                                  for d, g, data in rows))
    for m in range(3, 42, 2):
        assert evaluate(m, tables)[:2] == direct(m)
    print("full resultant match, odd m from 3 through 41")
    for m in (31, 61, 1861):
        assert evaluate(m, tables)[0] == 0
    for m in (15, 225, 15*p, 225*p**7):
        wild = 1
        u = m
        while u % p == 0:
            u //= p
            wild *= p*p
        assert evaluate(m, tables)[0] == wild
    h = tables[3][0]
    for j, expected in [(1, 1), (9, 21), (21, 7), (25, 13), (45, 0), (49, 38)]:
        assert int(nmod_poly([1]*j, p).resultant(h)) == expected
    m = D59*1714897
    assert quarter(m*m) and evaluate(m, tables) == (13, -1, {D59: 13})
    print("degree-13 orbit", m, evaluate(m, tables))

    tree = next(data for d, g, data in tables[24][1] if d == 5)
    prefix = max(tree)
    assert p**86 <= prefix < p**87
    lo = prefix*p**101
    m = isqrt(lo)+1
    m += (5-m) % 10
    if m % p == 0:
        m += 10
    assert lo < m*m < lo+p**100 and quarter(m*m)
    assert evaluate(m, tables) == (87, 1, {5: 87})
    print("sharp example", m, evaluate(m, tables))
    spectrum(tables)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to check all assertions")
    tables = catalogue()
    if not sys.argv[1:]:
        checks(tables)
    for arg in sys.argv[1:]:
        print(arg, evaluate(int(arg), tables))
