"""Exact checks for radical-subgroup-bounds.md. Requires python-flint 0.9.0."""

from math import gcd, isqrt, lcm, prod
from flint import fmpz, fmpz_poly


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
    """Compute V and exponent E using integral multiplication, not factoring V."""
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
        adj = fmpz_poly([1])
        for u in range(2, d):
            if gcd(d, u) == 1:
                inv = pow(u, -1, d)
                adj = (adj * fmpz_poly([a[(inv*i) % d] for i in range(d)])) % f
        val = (adj*y) % f
        assert val.degree() == 0 and val[0] > 0
        r = val[0]
        if n < 500 and d < 100:
            assert r == f.resultant(y)
        g = r
        for c in adj.coeffs():
            g = g.gcd(c)
        v *= r
        e = e.lcm(r//g)
    assert v % e == 0
    return l, v, v//e


def widths(m):
    n = m*m
    assert in_quarter(n) and leading_digit(n, 3) == 2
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


def main():
    for m in (5, 7, 21, 29):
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
    for a, b in [(2, 2), (9, 5), (10, 17), (20, 30)]:
        m = 3**a * 5**b
        pairs = widths(m)
        assert len(pairs) == 4*a*b
        assert prod(d for d, _ in pairs) == (15*m*m)**(2*a*b)
        print("powers", a, b, "groups", len(pairs), "D bits",
              prod(width for _, width in pairs).bit_length())
    l, v, h = actual(225**2, [15, 45])
    print("partial", [15, 45], "bits", v.bit_length(), "H", h)
    assert v % 8 == 1 and not v.is_square()


if __name__ == "__main__":
    main()
