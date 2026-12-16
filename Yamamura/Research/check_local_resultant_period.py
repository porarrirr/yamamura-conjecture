"""Finite controls for local-resultant-period.md. Run without -O."""

from math import gcd, lcm
from collections import Counter

from sympy import Matrix, Poly, ZZ, __version__, n_order, primerange, resultant, symbols


x = symbols("x")


def term(p, e, j, mod):
    while j % p == 0:
        j //= p
        e -= 1
    return pow(p, e, mod) * pow(j, -1, mod) % mod


def polynomial(coeff):
    return Poly.from_list(coeff[::-1], gens=x, domain=ZZ)


def prefix(n, p, prec):
    exp = 0
    while p ** (exp + 1) <= n:
        exp += 1
    assert exp >= prec
    power = p ** (exp - prec + 1)
    top = n // power
    mod = p ** prec
    u = polynomial([0] + [term(p, prec - 1, j, mod) for j in range(1, top + 1)])
    return exp, power, top, u


def geom_resultant(d, poly):
    if d == 1:
        return 1
    return int(resultant(polynomial([1] * d), poly))


def small():
    counts = Counter()
    for n in range(3, 90, 2):
        for p in (2, 3, 5, 7):
            for prec in range(1, 5):
                mod = p ** prec
                if n < mod:
                    continue
                exp, power, _, u = prefix(n, p, prec)
                full = polynomial([0] + [term(p, exp, j, mod) for j in range(1, n + 1)])
                expected = geom_resultant(n, full) % mod
                for g in (gcd(n, power), gcd(n, gcd(power, p ** (prec - 1)))):
                    row = geom_resultant(n // g, u)
                    actual = pow(int(u.eval(1)), g - 1, mod) * pow(row, g, mod)
                    assert actual % mod == expected, (n, p, prec, g)
                counts["full"] += 1
                counts["ramified"] += int(n % p == 0)
                counts["capped"] += int(gcd(n, power) > g)
    return counts


def row(h, u, mod):
    """Unit top coefficient only. Evaluate G_h at the companion matrix."""
    size = u.degree()
    leading_inv = pow(int(u.LC()), -1, mod)
    mat = Matrix.zeros(size)
    for j in range(size):
        mat[j, size - 1] = (-int(u.nth(j)) * leading_inv) % mod
        if j:
            mat[j, j - 1] = 1
    one = Matrix.eye(size)
    power = one
    total = Matrix.zeros(size)
    for bit in bin(h)[2:]:
        total = (total * (one + power)) % mod
        power = (power * power) % mod
        if bit == '1':
            total = (total + power) % mod
            power = (power * mat) % mod
    return pow(int(u.LC()), h - 1, mod) * int(total.det(method="bareiss")) % mod


def large():
    counts = Counter()
    for p, prec in ((2, 3), (3, 2), (3, 3), (5, 2), (7, 2)):
        mod = p ** prec
        for d in range(1, p):
            # Overestimate the lcm of the orders by including every degree <= d.
            period = p ** (2 * prec - 1) * lcm(*(p ** i - 1 for i in range(1, d + 1)))
            step = lcm(2, period)
            e = 3 * prec
            while p ** (e - prec + 1) < (10 * mod + 1) * step:
                e += 1
            for v in range(prec + 2 if p != 2 else 1):
                n = d * p ** e + p ** v * (1 + (d * p ** e) % 2)
                expected = None
                for t in (0, 1, 3, 9):
                    degree = n + t * step
                    exp, power, top, u = prefix(degree, p, prec)
                    assert exp == e and top == d * p ** (prec - 1)
                    g = gcd(degree, power)  # No cap and no period reduction.
                    val = pow(int(u.eval(1)), g - 1, mod) * pow(row(degree // g, u, mod), g, mod) % mod
                    if t == 0:
                        expected = val
                    else:
                        assert val == expected, (degree, p, prec)
                        counts["matches"] += 1
                        counts["ramified"] += int(degree % p == 0)
                        counts["zero"] += int(val == 0)
                        counts["nonzero_nonunit"] += int(val != 0 and val % p == 0)
    return counts


def example():
    roots = (15269877, 15436197)
    assert roots[1] - roots[0] == lcm(8, 54, *(p - 1 for p in primerange(5, 32)))

    def data(m):
        n = m * m
        binary = (n.bit_length(), n >> (n.bit_length() - 3))
        assert binary[1] == 6 and m % 3 == 0
        local = []
        for p in (2, 3):
            e, power, b, u = prefix(n, p, 2)
            g = gcd(n, power)
            if p == 2:
                # U = 2X + X^2 + 2X^3 mod 4. The product of X^2 is one.
                # The first-order correction is 2 sum(z + z^-1) = -4.
                assert b == 3 and g == 1
                val = 1
            else:
                val = pow(int(u.eval(1)), g - 1, p*p) * pow(row(n // g, u, p*p), g, p*p) % (p*p)
            local.append((p, e, b, val))
        signs = []
        first = None
        for p in primerange(5, 98):
            e, _, d, _ = prefix(n, p, 1)
            residue = 3 * (1 + pow(2, n, p)) % p
            if p <= 31:
                signs.append((p, e if d == 2 else None, residue))
            if d == 2 and pow(residue, (p - 1) // 2, p) == p - 1:
                first = p
                break
        assert first == 97
        return binary, local, signs

    before = data(roots[0])
    assert before == data(roots[1])
    print("common data", before)
    for p, e, j, divided in ((19, 11, 0, 16), (3083, 4, 1965, 639)):
        n = roots[1] ** 2
        assert p in primerange(p, p + 1) and n % p and pow(-2, n, p) == 1
        assert n // p ** (e - 1) == 2 * p + j and 0 <= j < p
        w = pow(-2, p ** (e - 1), p*p)
        value = sum(term(p, 1, i, p*p) * pow(w, i, p*p) for i in range(1, 2*p + j + 1))
        assert value % (p*p) == divided * p
        print("contact", p, "conductor", n_order(-2, p), "digit", j, "divided", divided)


if __name__ == "__main__":
    print("SymPy", __version__)
    print("direct", dict(small()), flush=True)
    print("period", dict(large()))
    example()
