"""Prime-power odd-valuation ranks. CPython 3.12, standard library.

Controls on the first digit in F_2[X]/Phi_d, decomposition groups,
and a prescribed Q3 degree with three large but rationally even ranks.
"""
from math import gcd, isqrt


def factors(x):
    p = 2
    while p * p <= x:
        if x % p == 0:
            yield p
            while x % p == 0:
                x //= p
        p += 1
    if x > 1:
        yield x


def phi(n):
    out = n
    for p in factors(n):
        out -= out // p
    return out


def rank(columns):
    pivots = {}
    for x in columns:
        while x:
            k = x.bit_length()
            if k not in pivots:
                pivots[k] = x
                break
            x ^= pivots[k]
    return len(pivots)


def digit(d, q, a):
    """Reduce X^a + X^(-a) using the monic cyclotomic relation."""
    step = d // q
    modulus = ((1 << d) - 1) // ((1 << step) - 1)
    degree = d - step
    v = (1 << (a % d)) ^ (1 << (-a % d))
    while v.bit_length() > degree:
        v ^= modulus << (v.bit_length() - degree - 1)
    return v


def contrasts(d, q):
    size = phi(d)
    s = size // 2
    g = next(g for g in range(2, d) if g % q and
             all(pow(g, size // p, d) != 1 for p in factors(size)))
    unfiltered = [g if d == q else pow(g, size // q, d)]
    filtered = [pow(g, size // p if p != 2 else size // 4, d)
                for p in factors(s)]
    labels = [pow(g, i, d) for i in range(s)]
    for ops, goal in ((unfiltered, s - (1 if d == q else s // q)),
                      (filtered, phi(s))):
        columns = []
        for a in labels:
            terms = [a]
            for u in ops:
                terms += [(u * x) % d for x in terms]
            col = 0
            for x in terms:
                col ^= digit(d, q, x)
            columns.append(col)
        assert rank(columns) == goal and columns[0]
        if d != q:
            assert any(u % (d // q) == 1 for u in ops)
    # Test membership in <p> by the exponents in the cyclic group.
    for i in range(1, size):
        if i == s:
            continue
        step = gcd(i, size)
        assert any(pow(u, size // step, d) == 1 for u in filtered)
    return size - 2, s - (1 if d == q else s // q), phi(s)


def check_operators():
    totals = [0, 0, 0, 0]
    for d in range(5, 1025, 2):
        qs = list(factors(d))
        if len(qs) == 1:
            row = (1, *contrasts(d, qs[0]))
            totals = [x + y for x, y in zip(totals, row, strict=True)]
    print("prime powers, residues, two rank sums:", totals)


def leading_digits(a, p, length):
    """Outward-rounded interval for 9^a between lo*p^e and hi*p^e."""
    lo = hi = 1
    e = 0
    for bit in bin(a)[2:]:
        b = 9 ** int(bit)
        lo, hi, e = b * lo**2, b * hi**2, 2 * e
        while hi > 2**144:
            lo //= p
            hi = -(-hi // p)
            e += 1
    scale = 1
    while scale * p**length <= lo:
        scale *= p
        e += 1
    value = lo // scale
    assert value == hi // scale and p**(length - 1) <= value < p**length
    return e + length - 1, value


def contacts(p, a):
    """All nontrivial 3-power orders at p, with depth-one test."""
    assert p % 3 == 1 and all(p % i for i in range(2, isqrt(p) + 1))
    e, digits = leading_digits(a, p, 2)
    j, b = divmod(digits, p)
    assert e >= 2
    v = 1
    while (p - 1) % (3 * v) == 0:
        v *= 3
    assert v <= 9**min(a, 5)
    inv = [0] + [pow(i, -1, p) for i in range(1, p)]
    out = []
    for x in range(2, p):
        if pow(x, v, p) != 1:
            continue
        d = v
        while pow(x, d // 3, p) == 1:
            d //= 3
        # Extensions of degree f have minimal polynomial X^f - x.
        if d == v:
            f = 3
            while f < j:
                rem = [0] * f
                for k in range(1, j + 1):
                    rem[k % f] += pow(x, k // f, p) * inv[k]
                assert any(y % p for y in rem)
                f *= 3
        y = pow(x, p, p**2)
        assert pow(y, p, p**2) == y
        top = sum(pow(y, k, p**2) * pow(k, -1, p**2)
                  for k in range(1, j + 1)) % (p**2)
        if top % p:
            continue
        # The second sum has period p*d and zero sum per period.
        low = sum(pow(x, k, p) * inv[k % p]
                  for k in range(1, (j * p + b) % (p * d) + 1))
        z = (top // p + low) % p
        assert z
        out.append((d, x, z))
    return e, j, b, out


def check_cancellation():
    a = 159354000
    assert leading_digits(a, 2, 3)[1] == 6
    data = {
        37: (96966071, 13, 19, [(9, 33, 27), (9, 34, 28)]),
        109: (74634525, 89, 80, [(27, 22, 94), (27, 89, 29)]),
        1297: (48848471, 504, 421, [(81, 432, 961), (81, 642, 757)]),
        19: (118914512, 2, 12, [(9, 17, 17)]),
    }
    total = 0
    for p, record in data.items():
        v = contacts(p, a)
        assert v == record
        if p == 19:
            (d, x, _), = v[3]
            assert rank(1 << pow(x, k, p) for k in range(1, d) if k % 3) == 6
            continue
        (d, x, _), (_, y, _) = v[3]
        rows = [(1 << pow(x, k, p)) ^ (1 << pow(y, k, p))
                for k in range(1, d) if k % 3]
        r = rank(rows)
        assert r == {37: 4, 109: 17, 1297: 53}[p]
        print("p, order, rank, rational valuation:", p, d, r, len(v[3]))
        total += r
    assert total == 74
    p = 359
    assert list(factors(p)) == [p] and leading_digits(a, p, 1)[1] == 2
    assert pow(3 * (pow(2, pow(9, a, p - 1), p) + 1), (p - 1) // 2, p) == p - 1
    print("joint rank on the even columns:", total, "v_19(W) = 1")


def check_family_count(m, ps):
    # Enumerate all divisors of m^2 and all possible prime-power bases.
    n = m * m
    divisors = [1]
    possible = []
    for p in ps:
        powers = [1]
        while n % (p * powers[-1]) == 0:
            powers.append(powers[-1] * p)
        divisors = [d * u for d in divisors for u in powers]
        possible += [u for u in powers[1:] if u * u <= m]
    selected = {}
    for e in divisors:
        for d in possible:
            if e % d:
                continue
            t = e // d
            if gcd(t, d) > 1 or any(t % (p * p) == 0 for p in ps):
                continue
            if t > 1 or d > 3:
                selected[e] = 2 if t > 1 else 1
    s = len(ps)
    u = int(3 in ps) + sum(p * p > m for p in ps)
    j = sum(x not in ps for x in possible)
    count = 2**s - 1 - u + 2**(s - 1) * j
    bare = s - u + j
    assert len(selected) == count and sum(selected.values()) == 2 * count - bare
    return j, count, bare, 2 * count - bare


def check_counts():
    count = 0
    for m in range(9, 10002, 2):
        ps = list(factors(m))
        if ps != [m]:
            check_family_count(m, ps)
            count += 1
    m = 3**6 * 5 * 7 * 11 * 13
    assert m == 3648645
    n = m * m
    assert (n >> (n.bit_length() - 3)) == 6
    assert 2 * 7**15 <= n < 3 * 7**15
    assert pow(3 * (pow(2, n, 7) + 1), 3, 7) == 6
    data = check_family_count(m, list(factors(m)))
    assert data == (9, 174, 13, 335)
    print("small odd composites, large example counts:", count, data)


if __name__ == "__main__":
    check_operators()
    check_cancellation()
    check_counts()
