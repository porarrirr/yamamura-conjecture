"""Exact local and rank checks for the semiprime obstruction candidate.

Python 3.12 and SymPy 1.14.  All exponents, cuts and rank tests are exact.
The sample meets the local conclusions.  The large CRT prescription used to
prove abundance is sufficient only, and is not imposed on this sample.
"""

from math import gcd, lcm

from sympy import Poly, cyclotomic_poly, isprime, symbols

X = symbols("X")
B, R = 13, 50_874_277
M = B * R
N = M**2
INDICES = [(i, j) for j in range(3) for i in range(3) if i + j]
TESTS = [(19541, 977), (19661, 983), (19709, 379), (19853, 709),
         (19861, 331), (19973, 4993), (19997, 4999), (20357, 727)]


def chi(value, p):
    a = pow(int(value), (p - 1) // 2, p)
    return -1 if a == p - 1 else a


def digit(p):
    t = N
    while t >= p:
        t //= p
    return t


def prefix_resultant(d, f, p):
    """Res(1+...+X^(d-1), f) mod p by binary geometric sums mod f."""
    x = Poly(X, X, modulus=p)
    power, total = Poly(1, X, modulus=p), Poly(0, X, modulus=p)
    for bit in bin(d)[2:]:
        total = (total * (power + 1)).rem(f)
        power = (power * power).rem(f)
        if bit == '1':
            total = (total + power).rem(f)
            power = (power * x).rem(f)
    assert d % 2 and not total.is_zero
    # SymPy exchanges arguments when the first degree is smaller.
    # Here f is monic in the resultant and has strictly higher degree.
    return pow(int(f.LC()), d - 1, p) * int(f.monic().resultant(total)) % p


def columns(prefix, p):
    """Invert the divisor products of the eight nontrivial conductors."""
    ans = {}
    for i, j in INDICES:
        value = prefix[i, j]
        if i and j:
            value *= prefix[i - 1, j - 1]
        if i:
            value *= pow(prefix[i - 1, j], -1, p)
        if j:
            value *= pow(prefix[i, j - 1], -1, p)
        ans[i, j] = value % p
    return ans


def digit_checks():
    assert isprime(B) and isprime(R) and R > B**2
    lower = 1 << (N.bit_length() - 1)
    assert 3 * lower < 2 * N and 4 * N < 7 * lower
    for i, j in INDICES:
        mu = 0 if max(i, j) > 1 else (-1)**(i + j)
        phi = (B - 1 if i else 1) * B**max(0, i-1)
        phi *= (R - 1 if j else 1) * R**max(0, j-1)
        assert (1 + 20*mu + 4*(2*mu**2 - phi - mu)) % 8 == 1
    for p in (3, 5, 7, B):
        h = digit(p)
        f = Poly(sum(pow(k, -1, p) * X**k for k in range(1, h+1)), X, modulus=p)
        period = lcm(p-1, *(p**t.degree() - 1 for t, _ in f.factor_list()[1] if t.eval(0)))
        assert M % period == 1
        if p == B:
            assert f.eval(1)
        else:
            assert M % p == 1 and gcd(B, period) == 1
        prefix = {(i, j): prefix_resultant(B**i * R**j, f, p)
                  for i in range(3) for j in range(3)}
        assert all(prefix.values())
        if p < B:
            assert prefix[2, 2] == 1
            assert all(prefix[i, j] == prefix[i+1, j+1] for i in range(2) for j in range(2))
        word = [chi(a, p) for a in columns(prefix, p).values()]
        if p in (3, 5, B):
            assert word == [1] * 8
        print("prime", p, "digit", h, "period", period, "columns", word)


def large_ramified_check():
    c = B**2
    assert digit(R) == c
    scale = lcm(*range(1, c+1))
    f = Poly.from_list([scale // k for k in range(c, 0, -1)] + [0], X)
    signs = []
    for d in (1, B, c):
        phi = Poly(cyclotomic_poly(d, X), X)
        value = int(f.resultant(phi)) * (-1)**(f.degree()*phi.degree())
        assert value % B and value % R
        if d > 1:
            assert chi(value, B) == chi(value, R) == 1
        signs.append(chi(value, R))
    # Remaining six factors at R have even ramification exponent.
    print("prime", R, "integer D signs for 1, b, b^2", signs)


def band_checks():
    basis = {}
    for p, u in TESTS:
        assert isprime(p) and isprime(u) and p % 8 == 5
        assert 2*p**4 < N < 3*p**4
        assert (p-1) % u == 0 and u**50 > p**27 and pow(-2, (p-1)//u, p) != 1
        prefix = {(i, j): (1 - pow(-2, B**i * R**j, p)) * pow(3, -1, p) % p
                  for i in range(3) for j in range(3)}
        assert all(prefix.values())
        row = sum((chi(v, p) == -1) << k for k, v in enumerate(columns(prefix, p).values()))
        while row and row.bit_length() in basis:
            row ^= basis[row.bit_length()]
        assert row
        basis[row.bit_length()] = row
    print("common exponent 4, conductor rank", len(basis))
    assert len(basis) == 8


def fiber_checks():
    p, u = TESTS[0]
    h = (p - 1)//u
    assert gcd(u, h) == 1
    theta = pow(-2, u * pow(u, -1, h), p)
    assert pow(theta, h//2, p) == p-1
    rows = [0]
    for x in range(1, u):
        t = R + h * ((x-R) * pow(h, -1, u) % u)
        vals = [chi(3 * (1 - pow(-2, B**i * t**j, p)), p)
                for j in (1, 2) for i in range(3)]
        assert 0 not in vals
        rows.append(sum((v == -1) << k for k, v in enumerate(vals)))
    for mask in range(1, 64):
        signs = [(mask & row).bit_count() % 2 for row in rows]
        assert set(signs[1:]) == {0, 1}
        if mask & 7:
            assert any(signs[x] != signs[-x] for x in range(1, u))
    print("all 63 nonempty moving products attain both signs, 56 by opposite pairs")


if __name__ == "__main__":
    digit_checks()
    large_ramified_check()
    band_checks()
    fiber_checks()
