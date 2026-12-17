"""Exact checks for binary-split-rows.md. Run under CPython without -O."""

from math import isqrt, lcm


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


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions are required")
    small_checks()
    mixed_patterns()
    check_seed(174, 800000)
    check_seed(302, 1000000)
