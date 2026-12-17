"""Exact integer tests for conductor-sign-matrices.md. Run without -O."""
from itertools import product
from math import gcd, isqrt, lcm

X = isqrt((8 << 3072) // 5) + 1
Y = 101 * X // 100
PROBES = (24888503, 24889223, 24890183, 24891743, 24894743,
          24896063, 24896303, 24897143, 24897359)
CUTS = ((10067, 231), (15277, 221), (21937, 213), (30809, 206),
        (58391, 194), (58393, 194), (69379, 191), (78059, 189))


def prime(p):
    return p >= 2 and all(p % j for j in range(2, isqrt(p) + 1))


def touches(p):
    w = p
    while 2 * w * p <= Y * Y:
        w *= p
    return 2 * w <= Y * Y and X * X < 3 * w


def certified_factor(base, residues, start, steps, witness):
    """CRT followed by a proof that every prime factor exceeds the square root."""
    r, modulus = 1, base
    for p, a in zip(PROBES, residues, strict=True):
        v = p // 2
        assert a % 2 and gcd(a, v) == gcd(modulus, v) == 1
        r += modulus * ((a - r) * pow(modulus, -1, v) % v)
        modulus *= v
    q = start + (r - start) % modulus + steps * modulus
    assert modulus.bit_length() == 742 and q.bit_length() == 769
    assert (q - 1) % base == 0 and (q - 1) % (1 << 386) == 0
    assert q < (1 << 386)**2 and pow(witness, (q - 1) // 2, q) == q - 1
    assert all((q - a) % (p - 1) == 0 for p, a in zip(PROBES, residues, strict=True))
    return q


def signs(p, u, v, check=False):
    """Invert the prefix products (1+2^d)/3 on the two-dimensional divisor grid."""
    bits, prefixes = [], []
    for k in range(9):
        j, i = divmod(k, 3)
        prefix = (1 + pow(2, u**i * v**j, p)) * pow(3, -1, p) % p
        assert prefix
        prefixes.append(prefix)
        bits.append(int(pow(prefix, p // 2, p) != 1))
    assert not bits[0]
    ans = 0
    for k in range(1, 9):
        j, i = divmod(k, 3)
        b = bits[k]
        if i:
            b ^= bits[k - 1]
        if j:
            b ^= bits[k - 3]
        if i and j:
            b ^= bits[k - 4]
        ans |= b << (k - 1)
    if check:
        # Instead divide by each proper divisor's value before taking symbols.
        values = [1]
        for k in range(1, 9):
            j, i = divmod(k, 3)
            value = prefixes[k]
            for h, z in enumerate(values):
                if h % 3 <= i and h // 3 <= j:
                    value = value * pow(z, -1, p) % p
            values.append(value)
            assert pow(value, p // 2, p) == (p - 1 if ans & (1 << (k - 1)) else 1)
        assert ans.bit_count() % 2 == bits[8]
    return ans


def missed(rows, columns):
    return [mask for mask in range(1, 1 << columns)
            if all((row & mask).bit_count() % 2 == 0 for row in rows)]


def main():
    assert 3 * (1 << 3072) < 2 * X**2 and 4 * Y**2 < 7 * (1 << 3072)
    small = [p for p in range(5, 3001) if prime(p) and touches(p)]
    assert len(small) == 33
    base = lcm(1 << 386, *(p - 1 for p in small))
    for p in PROBES:
        assert prime(p) and prime(p // 2) and p % 24 == 23
        assert 2 * p**125 <= X**2 and Y**2 < 3 * p**125
        # These are exponent residues. No primality is assumed for the labels.
        table = {signs(p, u, v) for u, v in product(range(5, 40, 2), range(5, 600, 2))}
        assert table == set(range(256))
    print("Each of nine probes admits all 256 rows on the residue grid.")

    u = certified_factor(base, [7, 5, 9, 11, 35, 17, 9, 5, 27],
                         isqrt(X) * 9 // 10, 167, 31)
    a = certified_factor(base, [71, 159, 63, 215, 39, 165, 41, 335, 303],
                         (X + u - 1) // u, 117, 31)
    b = certified_factor(base, [71, 159, 63, 215, 39, 165, 41, 575, 557],
                         (1009 * X + 1000 * u - 1) // (1000 * u), 32, 37)
    assert u < a < b and X <= u * a < u * b <= Y
    paired = []
    for v, last in ((a, [0, 128]), (b, [128, 0])):
        assert len(str(u * v)) == 463
        assert all(signs(p, u, v, True) == 0 for p in small)
        rows = [signs(p, u, v, True) for p in PROBES]
        assert rows == [128 | (1 << i) for i in range(7)] + last
        assert missed(rows[:7], 8) == [255] and not missed(rows, 8)
        paired.append(rows)
        print("463-digit root, 33 small tests clear, nine rows", rows)

    controls = [s | (t << 8) for s, t in zip(*paired, strict=True)]
    assert len(missed(controls, 16)) == 127  # rank nine before the first-to-second band transitions
    for p, e in CUTS:
        assert prime(p) and p**e <= (u * a)**2 < 2 * p**e <= (u * b)**2 < 3 * p**e
        controls.append(signs(p, u, b, True) << 8)
    assert not missed(controls, 16)
    print("All 65535 nonempty products detected on the two degrees together.")


if __name__ == "__main__":
    main()
