"""Exact checks for radical-subgroup-bounds.md. Requires python-flint 0.9.0."""

from math import isqrt, lcm, prod
from flint import fmpz, fmpz_poly, fmpq_poly, nmod_poly


def prime(n):
    return n > 1 and all(n % p for p in range(2, isqrt(n)+1))


def divisors(n):
    return [i for i in range(2, n+1) if n % i == 0]


def leading_digit(n, p):
    while n >= p:
        n //= p
    return n


def in_quarter(n):
    base = 1 << (n.bit_length()-1)
    return 6*base <= 4*n < 7*base


def actual(n, ds):
    """Compute V and exponent E by inverting the actual element over the rationals."""
    l = fmpz(1)
    for k in range(1, n+1):
        l = l.lcm(k)
    length = lcm(*ds)
    coeff = [fmpz(0)]*length
    coeff[0] = l
    for k in range(1, n+1):
        coeff[k % length] += l // k
    v, e = fmpz(1), fmpz(1)
    for d in ds:
        f = fmpz_poly.cyclotomic(d)
        a = [sum(coeff[k::d]) for k in range(d)]
        y = fmpz_poly(a) % f
        g, inv, _ = fmpq_poly(y).xgcd(fmpq_poly(f))
        assert g == 1
        assert (inv*fmpq_poly(y)) % fmpq_poly(f) == 1
        r = f.resultant(y)
        assert r > 0 and r % inv.denom() == 0
        if d in (3, 9, 15, 45):
            assert r % 8 == 5
        v *= r
        e = e.lcm(inv.denom())
    assert v % e == 0
    return l, v, v//e


def widths(m):
    n = m*m
    assert in_quarter(n) and (leading_digit(n, 3) == 2 or leading_digit(n, 5) >= 2)
    out = []
    u = 3
    while n % u == 0:
        v = 5
        while n % v == 0:
            d = u*v
            width = 2*(u-1)*(v-1)-1
            assert width >= d
            out.append((d, width))
            v *= 5
        u *= 3
    return out


def small_primes():
    # All primes up to n, with 2 excluded since A mod 2 is a monomial.
    n = 225**2
    ds = (15, 45)
    phis = {d: list(map(int, fmpz_poly.cyclotomic(d).coeffs())) for d in ds}
    hits = {d: [] for d in ds}
    for p in range(3, n+1, 2):
        if not fmpz(p).is_prime():
            continue
        b = leading_digit(n, p)
        if b == 1:
            continue
        h = nmod_poly([pow(i, -1, p) for i in range(1, b+1)], p)
        for d in ds:
            g = h.gcd(nmod_poly(phis[d], p))
            if g.degree() > 0:
                hits[d].append((p, b, g.degree()))
    print("small primes", hits)
    assert hits == {15: [(61, 13, 1)], 45: []}

    p = 61
    x = nmod_poly([0, 1], p)
    h = nmod_poly([pow(i, -1, p) for i in range(1, 14)], p)
    assert (x.pow_mod(n, h)-1).gcd(h) == x-12
    z = pow(12, p, p**2)
    assert z == 2696 and pow(z, p, p**2) == z and pow(z, 15, p**2) == 1
    s = sum(pow(z, j, p**2) * (pow(j//p, -1, p**2) if j % p == 0
            else p*pow(j, -1, p)) for j in range(1, n//p+1)) % (p**2)
    assert s == 41*p
    print("225 lift", z, "valuation coefficient", s//p)


def main():
    for m in (5, 7, 21):
        n = m*m
        assert in_quarter(n)
        l, w, h = actual(n, divisors(n))
        assert w % 8 == 1 and not w.is_square()
        if prime(m):
            c = ((int(l >> (n.bit_length()-1))-1)//2) % 2
            sign = (-1)**(c*((m-1)//2)) * int((l//n).jacobi(m))
            assert sign in (-1, 1)
            lower = 2*(n if sign < 0 else m)-1
        else:
            lower = prod(2*r-1 for r in (3, 7, 21))
        print("full", m, "bits", w.bit_length(), "H", h, "D", lower, "H<D", h < lower)
    for a, b in [(2, 2), (5, 6), (9, 5), (10, 17), (20, 30)]:
        m = 3**a * 5**b
        pairs = widths(m)
        assert len(pairs) == 4*a*b
        assert prod(d for d, _ in pairs) == (15*m*m)**(2*a*b)
        print("powers", a, b, "groups", len(pairs), "D bits",
              prod(width for _, width in pairs).bit_length())
    small_primes()
    _, v, h = actual(225**2, [15, 45])
    print("partial", [15, 45], "bits", v.bit_length(), "H", h)
    assert h == 1 and v % 8 == 1 and not v.is_square()


if __name__ == "__main__":
    main()
