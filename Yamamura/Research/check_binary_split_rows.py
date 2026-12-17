"""Exact checks for binary-split-rows.md. Run under CPython without -O."""

from math import gcd, isqrt, lcm


def primes(limit):
    prime = bytearray([1]) * (limit + 1)
    prime[:2] = b"\x00\x00"
    for i in range(2, isqrt(limit) + 1):
        if prime[i]:
            prime[i * i::i] = bytes((limit - i * i) // i + 1)
    return (p for p in range(2, limit + 1) if prime[p])


def band_power(n, p):
    r = 1
    while r * p <= n:
        r *= p
    return r if r > 1 and 2 * r < n < 3 * r else None


def ninth_root(p):
    assert p % 9 == 1
    for a in range(2, p):
        z = pow(a, (p - 1) // 9, p)
        if pow(z, 3, p) != 1:
            assert pow(z, 9, p) == 1
            return z
    raise AssertionError("missing primitive root")


def oriented(j, z, p):
    x = pow(2, 3 ** (j - 2), p)
    return (x + z) * (x + pow(z, -1, p)) % p


def determinant(a, p):
    d = 1
    for j, row in enumerate(a):
        k = next((k for k in range(j, len(a)) if a[k][j]), None)
        if k is None:
            return 0
        if j != k:
            a[j], a[k] = a[k], row
            d = -d
        row = a[j]
        d = d * row[j] % p
        inv = pow(row[j], -1, p)
        for w in a[j + 1:]:
            c = inv * w[j] % p
            if c:
                for i in range(j, len(a)):
                    w[i] = (w[i] - c * row[i]) % p
    return d


def direct_norm(n, s, z, p):
    # Multiplication by the actual cleared polynomial modulo X^s-z.
    L = lcm(*range(1, n + 1))
    coeff = [L % p] + [0] * (s - 1)
    for i in range(1, n + 1):
        q, r = divmod(i, s)
        coeff[r] = (coeff[r] + (L // i) * pow(z, q, p)) % p
    mat = [[coeff[(i - j) % s] * (z if i < j else 1) % p
            for j in range(s)] for i in range(s)]
    return determinant(mat, p)


def small_checks():
    count = 0
    for k, p in [(4, 37), (5, 109), (6, 19), (6, 271), (6, 307)]:
        n = 3 ** k
        u = band_power(n, p)
        assert u and u % 9 == 1
        c = (lcm(*range(1, n + 1)) // (2 * u)) % p
        z = ninth_root(p)
        for j in range(2, k + 1):
            s = 3 ** (j - 2)
            for i in (1, 2, 4):
                y = pow(z, i, p)
                pair = direct_norm(n, s, y, p) * direct_norm(n, s, pow(y, -1, p), p)
                assert pair % p == pow(c, 2 * s, p) * oriented(j, y, p) % p
                count += 1
    assert count == 66
    print("direct relative norm comparisons", count)


def rank(rows):
    basis = {}
    for x in rows:
        while x:
            j = x.bit_length() - 1
            if j not in basis:
                basis[j] = x
                break
            x ^= basis[j]
    return len(basis)


def independent_columns(rows, width):
    # Check a second time by transposing and using low-bit pivots.
    basis = {}
    for j in range(width):
        x = sum(((r >> j) & 1) << i for i, r in enumerate(rows))
        while x and (x & -x) in basis:
            x ^= basis[x & -x]
        if not x:
            return False
        basis[x & -x] = x
    return True


def check_seed(k, limit):
    n = 3 ** k
    assert k % 2 == 0
    m = 1 << (n.bit_length() - 3)
    assert 6 * m < n < 7 * m
    rows, rational, complete = [], [], []
    used, skipped = [], []
    for p in primes(limit):
        if p % 9 != 1 or p % 27 == 1 or not band_power(n, p):
            continue
        z = ninth_root(p)
        exps = (1, 2, 4)
        triples, atoms = [], []
        full = 3 * (pow(2, n, p) + 1) % p
        if not full:
            skipped.append(p)
            continue
        chi = lambda u: pow(u, (p - 1) // 2, p)
        a = 3
        for j in range(2, k + 1):
            values = [oriented(j, pow(z, i, p), p) for i in exps]
            atom = values[0] * values[1] * values[2] % p
            x = pow(2, 3 ** (j - 1), p)
            assert atom == (x * x - x + 1) % p and atom
            a = a * atom % p
            triples.append([int(chi(y) == p - 1) for y in values])
            atoms.append(int(chi(atom) == p - 1))
            assert sum(triples[-1]) % 2 == atoms[-1]
        assert 9 * a % p == full
        sign = int(chi(full) == p - 1)
        rational.append(sign + sum(v << i for i, v in enumerate(atoms[2:], 1)))
        for shift in range(3):
            bits = [t[(shift + i) % 3] for t in triples for i in range(3)]
            rows.append(sign + sum(b << i for i, b in enumerate(bits[6:], 1)))
            complete.append(int(chi(3) == p - 1) +
                            sum(b << i for i, b in enumerate(bits, 1)))
        used.append(p)
    width = 3 * (k - 3) + 1
    assert rank(rows) == width and independent_columns(rows, width)
    assert rank(rational) == k - 2
    print("K, primes, last, skipped, rank, rational rank, unshifted rank, band7",
          k, len(used), used[-1], len(skipped), rank(rows), rank(rational),
          rank(complete), bool(band_power(n, 7)))
    if k == 302:
        assert band_power(n, 7) == 7 ** 170
        assert rank(complete) == 3 * (k - 1) + 1


def mixed_patterns():
    # Auxiliary signs only, with no restriction on the leading band here.
    k = 16
    n = 101 ** 2 * 3 ** k
    assert 3 * 3 ** 8 < 2 * 101 ** 2 and 4 * 101 ** 2 < 7 * 3 ** 8
    seen = set()
    count = 0
    for p in primes(852427):
        if p % 9 != 1 or p % 27 == 1:
            continue
        full = 3 * (pow(2, n, p) + 1) % p
        if not full:
            continue
        z = ninth_root(p)
        x = pow(2, 3 ** (k - 2), p)
        values = []
        previous, old_atom = [1, 1, 1], 1
        for a in (1, 101, 101 ** 2):
            # Product over all a-th roots, followed by primitive extraction.
            u = pow(x, a, p)
            triple = []
            for i in (1, 2, 4):
                v = pow(z, i * a, p)
                triple.append((u + v) * (u + pow(v, -1, p)) % p)
            primitive = [v * pow(w, -1, p) % p for v, w in zip(triple, previous)]
            y = pow(2, a * 3 ** (k - 1), p)
            atom = (y * y - y + 1) % p
            assert atom and primitive[0] * primitive[1] * primitive[2] % p == (
                atom * pow(old_atom, -1, p) % p)
            previous, old_atom = triple, atom
            values.extend(primitive)
        count += 1
        bits = [int(pow(v, (p - 1) // 2, p) == p - 1) for v in values + [3, full]]
        for shift in range(3):
            row = [bits[3 * a + (i + shift) % 3] for a in range(3) for i in range(3)]
            seen.add(tuple(row + bits[9:]))
    assert count == 7522 and len(seen) == 2 ** 11
    print("mixed auxiliary primes, sign patterns", count, len(seen))


def several_exponents():
    def order(x, m):
        if m == 1:
            return 1
        y, i = x % m, 1
        while y != 1:
            y = y * x % m
            i += 1
        return i

    def phi_value(u, a):
        # Phi_{15}(-x) = (x^15+1)(x+1)/((x^3+1)(x^5+1)).
        def at(v):
            x = 1 << (v // 15)
            return (x ** 15 + 1) * (x + 1) // ((x ** 3 + 1) * (x ** 5 + 1))
        return at(u) if a == 1 else at(u * a) // at(u)

    h = [i for i in range(45) if pow(i, 4, 45) == 1]
    assert len(h) == 8 and len({i * j % 45 for i in h for j in (1, 2, 4)}) == 24
    norm_count, orbit_count, shared = 0, 0, 0
    for i in (4, 5):
        for j in (2, 3):
            u = 3 ** i * 5 ** j
            for a in (1, 7):
                atom = phi_value(u, a)
                for p in primes(10000):
                    if p % 15 != 1:
                        continue
                    w, f = u // gcd(u, p - 1), order(p, a)
                    v = w // gcd(w, f)
                    assert order(p, u) == w
                    assert order(pow(p, f, a * u), a * u) == v
                    assert v * (pow(p, f, a * u) - 1) % (a * u) == 0
                    orbit_count += 1
                    shared += int(v != w)
                    if p % 45 != 1 or p % 135 == 1 or p % 225 == 1:
                        continue
                    z = next(y for b in range(2, p)
                             if pow(y := pow(b, (p - 1) // 45, p), 15, p) != 1
                             and pow(y, 9, p) != 1)
                    k = u // 45
                    x = pow(2, k, p)
                    d = order(3, (p - 1) // 9)
                    e = order(5, (p - 1) // 5)
                    moved = k * pow(3, d, p - 1) * pow(5, e, p - 1)
                    assert pow(2, moved, p) == x
                    result = 1
                    for t in (1, 2, 4):
                        val = 1
                        for g in h:
                            b = pow(z, t * g, p)
                            if a == 1:
                                factor = x + b
                            else:
                                factor = sum((-b) ** l * x ** (6 - l) for l in range(7))
                            val = val * factor % p
                        result = result * val % p
                    assert result == atom % p
                    norm_count += 1
    assert norm_count > 0 and shared > 0
    print("mixed two-exponent norms, orbits, shared-factor orbits",
          norm_count, orbit_count, shared)


def concrete_box():
    n = 3 ** 48 * 5 ** 126
    dyadic = 1 << (n.bit_length() - 3)
    assert 6 * dyadic < n < 7 * dyadic
    labels = [l for l in range(1, 244) if n % l == 0]
    assert len(labels) == 14
    candidates = 0
    for l in labels:
        d = n // l
        for w in range(1, 2 * l):
            if d % w:
                continue
            for a in range(2, 2 * l // (w + 1) + 1, 2):
                if gcd(a, w) > 1 or a * (w + 1) >= 2 * l or (w == 1 and 2 * a >= l):
                    continue
                x = 1 + a * (d // w)
                assert pow(2, x - 1, x) != 1
                candidates += 1
    assert candidates == 735
    rows, norms = [], []
    exps = [g for g in range(45) if pow(g, 4, 45) == 1]
    for p in primes(1000000):
        if p % 45 != 1 or not band_power(n, p):
            continue
        full = 3 * (pow(2, n, p) + 1) % p
        if not full:
            continue
        z = next(y for b in range(2, p) if pow(y := pow(b, (p - 1) // 45, p), 15, p) != 1
                 and pow(y, 9, p) != 1)

        def bit(x):
            assert x % p
            return int(pow(x, (p - 1) // 2, p) == p - 1)

        def atom(d):
            v = pow(2, d, p) + 1
            if d % 3 == 0:
                v *= pow(pow(2, d // 3, p) + 1, -1, p)
            if d % 5 == 0:
                v *= pow(pow(2, d // 5, p) + 1, -1, p)
            if d % 15 == 0:
                v *= pow(2, d // 15, p) + 1
            return v % p

        small = [bit(full)] + [bit(atom(d)) for d in labels[1:]]
        rational = small.copy()
        triples = []
        for l in labels:
            d = n // l
            x = pow(2, d // 45, p)
            triple = []
            for t in (1, 2, 4):
                value = 1
                for g in exps:
                    value = value * (x + pow(z, t * g, p)) % p
                triple.append(value)
            v = atom(d)
            assert triple[0] * triple[1] * triple[2] % p == v
            rational.append(bit(v))
            triples.append([bit(y) for y in triple])
        norms.append(sum(v << j for j, v in enumerate(rational)))
        for s in range(3):
            data = small + [t[(s + j) % 3] for t in triples for j in range(3)]
            rows.append(sum(v << j for j, v in enumerate(data)))
    print("concrete mixed degree, candidates, test primes, ranks",
          n, candidates, len(norms), rank(rows), rank(norms))
    assert len(norms) == 100
    assert independent_columns(rows, 56) and independent_columns(norms, 28)


def full_mixed_rank():
    # A row for the products over all 1 < d | 3^i 5^j at the SAME degree.
    n = 3 ** 48 * 5 ** 126
    size = 49 * 127 - 1
    bit_chars = bytes.maketrans(b"\x00\x01", b"01")
    basis = {}
    tested = 0
    for p in primes(5000000):
        if p < 7 or not band_power(n, p) or (pow(2, n, p) + 1) % p == 0:
            continue
        tested += 1
        m = (p - 1) // 2
        base = pow(3, m, p)
        v = 2
        data = bytearray()
        for i in range(49):
            z = v
            for j in range(127):
                data.append(pow(z + 1, m, p) != base)
                z = pow(z, 5, p)
            v = pow(v, 3, p)
        assert data[0] == 0
        row = int(data[1:].translate(bit_chars), 2)
        while row:
            col = row.bit_length() - 1
            if col not in basis:
                basis[col] = row
                break
            row ^= basis[col]
        if len(basis) == size:
            break
    print("all mixed rational columns, usable primes, last prime", len(basis), tested, p)
    assert len(basis) == size and tested == 6224 and p == 3184123


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions are required")
    small_checks()
    mixed_patterns()
    several_exponents()
    check_seed(174, 800000)
    check_seed(302, 1000000)
    concrete_box()
    full_mixed_rank()
