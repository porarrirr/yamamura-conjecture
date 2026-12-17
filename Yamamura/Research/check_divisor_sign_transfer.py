"""Exact checks for DivisorSignTransfer. Run with Python 3.12 and SymPy 1.14."""

from math import lcm, prod

from sympy import Poly, Symbol, cyclotomic_poly, divisors, factorint, isprime, mobius, primerange
from sympy.ntheory.modular import crt


def bands(n, limit):
    """All second-band pairs with prime base between 5 and limit inclusive."""
    for p in primerange(5, min(limit, n // 2) + 1):
        w, e = p, 1
        while 3 * w <= n:
            w, e = w * p, e + 1
        if 2 * w <= n:
            yield p, e


def exact():
    """Compute actual integral resultants even at degenerate reductions."""
    x = Symbol("x")
    count = zeros = ramified = off_lattice = 0
    for n in (15, 25, 49, 55, 63, 75):
        scale = lcm(*range(1, n + 1))
        poly = Poly(scale + sum((scale // j) * x**j for j in range(1, n + 1)), x)
        packets = {d: int(cyclotomic_poly(d, x, polys=True).resultant(poly))
                   for d in range(3, n + 1, 2)}
        for p, e in bands(n, n):
            c = (scale // (2 * p**e)) % p
            assert c
            for s in range(1, n + 1, 2):
                value = prod(packets[d] for d in divisors(s) if d > 1)
                assert (3 * value - c**(s - 1) * (2**s + 1)) % p == 0
                count += 1
                zeros += value % p == 0
                ramified += s % p == 0
                off_lattice += n % s != 0
    assert zeros and ramified and off_lattice
    print("exact (entries, zero, p | s, s does not divide n):",
          count, zeros, ramified, off_lattice)


def legendre_bit(a, p):
    v = pow(a, (p - 1) // 2, p)
    assert v in (1, p - 1)
    return int(v != 1)


def rows(n, ds):
    """Two bases from independent evaluations at the same primes."""
    for p, e in bands(n, 15000):
        plus = {s: (1 + pow(2, s, p)) % p for s in [1] + ds}
        if not all(plus.values()):
            continue
        cumulative = primitive = 0
        for i, s in enumerate(ds):
            cumulative |= legendre_bit(3 * plus[s], p) << i
            # Phi_s(-2) for s odd > 1. Negative exponents invert units only.
            cyclo = prod(pow(plus[t], int(mobius(s // t)), p)
                         for t in divisors(s)) % p
            primitive |= legendre_bit(cyclo, p) << i
            mask = sum(1 << j for j, d in enumerate(ds) if s % d == 0)
            assert (primitive & mask).bit_count() % 2 == (cumulative >> i) & 1
        yield p, e, cumulative, primitive


def small_basis(m, factors):
    assert factorint(m) == factors and m >= 1284239
    n = m * m
    assert n >> (n.bit_length() - 3) == 6
    ds = divisors(n)[1:]
    # Retain only positive full signs first, then one negative full sign.
    r = len(ds)
    basis = {}
    chosen = []
    extra = None
    for row in rows(n, ds):
        x = row[2]
        if x >> (r - 1):
            if extra is None:
                extra = row
        else:
            while x:
                pivot = x.bit_length() - 1
                if pivot not in basis:
                    basis[pivot] = x
                    chosen.append(row)
                    break
                x ^= basis[pivot]
        if len(chosen) == r - 1 and extra:
            break
    assert len(chosen) == r - 1 and extra
    for col, expected in ((2, 1 << (r - 1)), (3, (1 << r) - 1)):
        missed = [mask for mask in range(1, 1 << r)
                  if not any((row[col] & mask).bit_count() % 2 for row in chosen)]
        assert missed == [expected]
        assert (extra[col] & expected).bit_count() % 2 == 1
    print("root, columns, nonempty products:", m, r, (1 << r) - 1)
    print("positive full sign:", [row[:2] for row in chosen], "negative:", extra[:2])


def signed_core():
    """Check the signed labels for m=3r with a proved prime r."""
    x = Symbol("x")
    for t, rho in ((1, 11), (3, 331), (9, 18837001)):
        assert int(cyclotomic_poly(5 * t, x).subs(x, -2)) == rho
        assert isprime(rho) and pow(-2, 5 * t, rho) == 1
        assert all(pow(-2, a, rho) != 1 for a in divisors(5 * t)[:-1])
        assert (pow(2, 5 * t, rho**2) + 1) % rho**2
    table = [(164231, 60, 32), (248231, 58, 17), (489431, 55, 23),
             (802031, 53, 39), (1036631, 52, 5), (1037831, 52, 9)]
    base_rows = [(29, 214, 248), (83, 163, 185)]
    v = lcm(*((p - 1) // 10 for p, _, _ in table))
    lo = 319 << 512
    start, step = map(int, crt([v, 5, 2**270], [-1, 3, 1]))
    start += ((lo // 3 - start) // step + 1) * step
    r = start + 469 * step
    # Every prime divisor of r has 3 of order divisible by 2^270.
    assert (r - 1) % 2**270 == 0 and pow(3, (r - 1) // 2, r) == r - 1
    assert 3 < r < 2**540 and (r + 1) % v == 0 and r % 5 == 3
    n = (3 * r)**2
    assert lo < 3 * r and 300 * r < 101 * lo
    assert n >> (n.bit_length() - 3) == 6
    columns = [(t, h) for t in (1, 3, 9) for h in (r, r*r)] + [(3, 1), (9, 1)]
    for p, e, expected in table + base_rows:
        assert isprime(p) and 2 * p**e <= n < 3 * p**e
        row = 0
        for i, (t, h) in enumerate(columns):
            bit = legendre_bit(3 * (1 + pow(2, t * h, p)), p)
            if p > 83:
                d = (p - 1) // 5
                assert d % 5 == 1 and p % 8 == 7
                z = pow(2, d, p)
                assert z != 1 and pow(z, 5, p) == 1
                sign = -1 if h == r else 1
                assert (h - sign) % d == 0
                j = t * (sign * h - 1) % 5
                assert bit == legendre_bit(3 * (1 + 2**t * pow(z, j, p)), p)
            row |= bit << i
        assert row == expected
    for mask in range(1, 256):
        assert any((mask & row).bit_count() % 2 for _, _, row in table + base_rows)
        assert any((mask & row).bit_count() % 2 for _, _, row in table) == bool(mask & 63)
    print("signed core (prime bits, tested products, rank):", r.bit_length(), 255, 8)


if __name__ == "__main__":
    exact()
    small_basis(1284263, {1284263: 1})
    small_basis(1289033, {137: 1, 97: 2})
    signed_core()
