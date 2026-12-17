"""Exact checks for §§1, 7 of research/strategies/split-prime-packing.md."""

from math import gcd, lcm

from sympy import Matrix, Poly, cyclotomic_poly, divisors, isprime, primitive_root, symbols, totient

X = symbols("X")


def relative_norm(coeffs, d, modulus, phi):
    """Multiply conjugates over the subfield and solve for its integral basis."""
    product = Poly(1, X)
    for u in range(1, d, modulus):
        if gcd(u, d) != 1:
            continue
        row = [0] * d
        for j, c in enumerate(coeffs):
            row[u * j % d] += c
        product = (product * Poly.from_list(row[::-1], X)).rem(phi)
    basis = [Poly(X ** (i * (d // modulus)), X).rem(phi) for i in range(int(totient(modulus)))]
    system = Matrix([[col.nth(k) for col in basis + [product]] for k in range(phi.degree())])
    reduced, pivots = system.rref()
    assert pivots == tuple(range(len(basis)))
    answer = [reduced[j, -1] for j in pivots]
    assert all(c.is_Integer for c in answer)
    return list(map(int, answer))


def split_depths(coeffs, modulus, p):
    """Evaluate at all lifts of primitive roots, ruling out depths >= 2."""
    assert isprime(p) and p % modulus == 1
    gen = int(primitive_root(modulus))
    root = pow(int(primitive_root(p)), p * ((p - 1) // modulus), p * p)
    assert pow(root, modulus, p * p) == 1
    depths = []
    for j in range(int(totient(modulus))):
        t = pow(root, pow(gen, j, modulus), p * p)
        value = 0
        for c in reversed(coeffs):
            value = (value * t + c) % (p * p)
        assert value != 0
        depths.append(int(value % p == 0))
    return depths


def check_rows(n, modulus, witnesses):
    common = lcm(*range(1, n + 1))
    coeffs = [common] + [common // j for j in range(1, n + 1)]
    poly = Poly.from_list(coeffs[::-1], X)
    ds = divisors(n)[1:]
    assert all(d in ds and d % modulus == 0 for d in witnesses.values())
    for d in ds:
        phi = Poly(cyclotomic_poly(d, X), X)
        resultant = abs(int(phi.resultant(poly)))
        assert resultant > 0
        for p, target in witnesses.items():
            assert (resultant % p == 0) == (d == target)
            assert resultant % (p * p) != 0
        if d % modulus:
            continue
        z = relative_norm(coeffs, d, modulus, phi)
        for p, target in witnesses.items():
            depths = split_depths(z, modulus, p)
            assert sum(depths) == int(d == target)
            if d == target:
                print(f"n={n} D={modulus} p={p} d={d} depths={depths}")


def rank_bound(k):
    a = (k + 3) // 4
    s = k - a + 1
    b = 0
    while 3**b < 256 * s:
        b += 1
    length = k - a - b
    assert a >= 2 and length > 0
    return 1 + length * (length + 1) // (2 * (k + 1))


if __name__ == "__main__":
    check_rows(81, 3, {2791: 9, 109: 27, 163: 81})
    check_rows(225, 5, {71: 5, 31: 15, 61: 15})
    for k, bound in [(32, 5), (2432, 676), (44358, 12465)]:
        assert rank_bound(k) == bound
        print(f"n=3^{k}  h >= {bound}")
