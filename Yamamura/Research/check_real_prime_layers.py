"""Direct inverse-pair products, cyclic ranks, and two Proth primes."""
from math import gcd, isqrt, prod


def prime(x):
    return x >= 2 and all(x % a for a in range(2, isqrt(x) + 1))


def pair_digit(q, d, e):
    # Compute (M*F)(X)*(M*F)(1/X) from all actual coefficients mod 8.
    n = q**2
    m = 1 << (n.bit_length() - 1)
    assert 6 * m < 4 * n < 7 * m
    coeff = {0: m % 8}
    for j in range(1, n + 1):
        power = j & -j
        c = (m // power) * pow(j // power, -1, 8) % 8
        if c:
            coeff[j] = c
    pair = [0] * e
    for j, a in coeff.items():
        for k, b in coeff.items():
            pair[(j - k) % e] += a * b
    pair[0] -= 1
    assert all(x % 4 == 0 for x in pair)
    word = [i for i, x in enumerate(pair) if (x // 4) % 2]

    # Take one member from each inverse pair above H.
    digit = bytearray(e)
    h = (q - 1) // d
    residues = {i for i in range(1, q) if pow(i, h, q) == 1}
    assert len(residues) == h and q - 1 in residues and 2 in residues
    for i in range(1, (e + 1) // 2):
        if i % q in residues:
            for j in word:
                digit[(i * j) % e] ^= 1
    expected = bytearray(e)
    if e == q:
        for i in residues:
            expected[i] ^= 1
            expected[(3 * i) % q] ^= 1
    # The two coefficient vectors agree modulo Phi_e over F_2.
    diff = [a ^ b for a, b in zip(digit, expected, strict=True)]
    assert all(diff[i] == diff[i % (e // q)] for i in range(e))
    assert any(expected) == (e == q)


def binary_rank(vectors):
    spans = {}
    for x in vectors:
        while x:
            r = x.bit_length()
            if r not in spans:
                spans[r] = x
                break
            x ^= spans[r]
    return len(spans)


def rotate(x, b, d):
    return ((x << b) & ((1 << d) - 1)) | (x >> (d - b))


def ranks():
    tests = 0
    for d in range(2, 129):
        primes = [i for i in range(3, d + 1, 2) if d % i == 0 and prime(i)]
        for mask in range(1 << len(primes)):
            chosen = [ell for i, ell in enumerate(primes) if mask & (1 << i)]
            image = 1
            size = d
            for ell in chosen:
                image ^= rotate(image, d // ell, d)
                size -= size // ell
            for b in range(1, d):
                t = d // gcd(d, b)
                word = image ^ rotate(image, b, d)
                goal = size if gcd(t, prod(chosen)) > 1 else size - size // t
                assert binary_rank(rotate(word, j, d) for j in range(d)) == goal > 0
                tests += 1
    return tests


def large_case(h, a, witness, d, detector, two, three):
    q = (h << a) + 1
    assert h < 2**a and pow(witness, (q - 1) // 2, q) == q - 1
    n = q*q
    assert (n >> (n.bit_length() - 3)) == 6
    assert (q - 1) % (2*d) == 0 and prime(d)
    assert pow(2, (q - 1) // d, q) == 1
    assert pow(3, (q - 1) // d, q) != 1
    for x, expected in [(2, two), (3, three)]:
        assert next(i for i in range(a + 1) if pow(x, h << i, q) == 1) == expected
    p = detector
    u = p
    while p*u <= n:
        u *= p
    assert prime(p) and 2*u <= n < 3*u
    assert pow(3 * (pow(2, n, p) + 1), (p - 1) // 2, p) == p - 1
    print("q, d, odd part after splitting, detector:", q, d, h // d, p)


if __name__ == "__main__":
    cases = [(41, 2), (113, 4), (157, 3), (331, 11), (457, 6), (641, 5), (641, 10)]
    for q, d in cases:
        assert prime(q) and (q - 1) % (2*d) == 0
        for e in (q, q*q):
            pair_digit(q, d, e)
    print("actual digit products, cyclic rank tests:", 2 * len(cases), ranks())
    large_case(225, 19, 7, 3, 419, 16, 16)
    large_case(5, 25, 3, 5, 29, 24, 25)
