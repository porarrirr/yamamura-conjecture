"""Sanity checks for the singular and regular alternatives in §1."""
from flint import fmpz_poly


def parts(n, p):
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v, n


def resultant(n, p, e, modulus):
    """Reduce the p-integral input coefficientwise, then use an integer resultant."""
    coeff = [p**e % modulus]
    for i in range(1, n + 1):
        v, unit = parts(i, p)
        coeff.append(p**(e-v) * pow(unit, -1, modulus) % modulus)
    return int(fmpz_poly([1] * n).resultant(fmpz_poly(coeff))) % modulus


def check():
    p, ell, e = 11, 5, 2
    assert pow(-2, ell, p) == 1
    z = pow(-2, p, p**2)
    assert pow(z, ell, p**2) == 1
    digits = []
    for j in range(p):
        u = 0
        for h in range(1, 2*p + j + 1):
            v, unit = parts(h, p)
            u += p**(1-v) * pow(z, h, p**2) * pow(unit, -1, p**2)
        assert u % p == 0
        digits.append(u // p % p)
    assert all(x != y for x, y in zip(digits, digits[1:]))
    print("divided digits", digits)

    singular = []
    for n in range(p**e, 3*p**e, 2):
        a, _ = parts(n, p)
        if n < 2*p**e:
            assert resultant(n, p, e, p) == 1
        elif n % ell:
            expected = pow(2, 1-n, p) * (1 + pow(2, n, p)) * pow(3, -1, p) % p
            assert resultant(n, p, e, p) == expected != 0
        else:
            assert a <= e - 1
            order = p**a
            r = resultant(n, p, e, p**(order+1))
            assert r % p**order == 0
            digit = digits[n // p - 2*p]
            assert bool(digit) == bool(r)
            singular.append((n, order, r // p**order))
    assert (275, 11, 7) in singular
    print("singular (degree, fiber size, divided resultant)", singular)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    check()
