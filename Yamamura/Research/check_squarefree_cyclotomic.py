"""Exact controls for squarefree second-band atoms and their transfer."""
from math import gcd, isqrt, prod

from sympy import cyclotomic_poly, divisors, factorint, jacobi_symbol, nextprime, symbols

X = symbols("X")


def controls():
    # Direct integer polynomial values.  Check all small odd squarefree indices
    # and test the obstruction whenever there really is an imprimitive prime.
    count = primitive = 0
    cases = []
    for d in range(3, 502, 2):
        factors = factorint(d)
        if max(factors.values()) != 1:
            continue
        count += 1
        a = int(cyclotomic_poly(d, X, polys=True).eval(-2))
        assert a % 8 == 3
        ell = gcd(a, d)
        if d == 3:
            assert a == ell == 3
            continue
        if ell > 1:
            assert ell == max(factors)
            h = d // ell
            assert pow(-2, h, ell) == 1 and (ell-1) % h == 0
            assert all(pow(-2, h//q, ell) != 1 for q in factorint(h))
            u = (1 << h) - 1
            assert a % u == 1 and a % (ell*ell) != 0
            if ell % 4 == 3:
                assert jacobi_symbol(ell, u) == -1
            cases.append((d, ell, u))
        stripped = a // ell
        assert isqrt(stripped)**2 < stripped
        if d <= 121:
            def valid(r, e):
                return (e % 2 == 1 and pow(-2, d, r) == 1
                        and all(pow(-2, d//q, r) != 1 for q in factors))
            assert any(valid(r, e) for r, e in factorint(stripped).items())
            primitive += 1
    print("control indices, direct primitive checks", count, primitive)
    print("imprimitive cases (index, prime, M)", cases)


def character(x, p):
    a = pow(x, (p-1)//2, p)
    assert a in (1, p-1)
    return int(a == p-1)


def transfer():
    # Includes the imprimitive cases 55 and 3.  All 63 squarefree
    # factors and the full product are tested in the *same* degree.
    m = 3*5*7*11*13*89
    n = m*m
    top = 1 << (n.bit_length()-1)
    assert m >= 1_284_239 and 6*top <= 4*n < 7*top
    ds = divisors(m)[1:]
    assert len(ds) == 63
    sub = {d: [e for e in ds if e < d and d % e == 0] for d in ds}
    direct = {d: int(cyclotomic_poly(d, X, polys=True).eval(-2))
              for d in ds if d <= 120}
    basis = {}
    p = n//3
    checked = rows = negative = 0
    first = None
    while len(basis) < len(ds)+1:
        p = int(nextprime(p))
        assert 2*p <= n < 3*p and p < 2**64 and rows < 160
        # (2^d+1)/3 is the product over all nontrivial divisors of d.
        # These rows implement the exact second-band reduction, including
        # the scalar removed when passing to the full product.
        a = {}
        row = 0
        for i, d in enumerate(ds):
            den = 3*prod(a[e] for e in sub[d]) % p
            a[d] = (pow(2, d, p)+1)*pow(den, -1, p) % p
            if d in direct:
                assert a[d] == direct[d] % p
                checked += 1
            row |= character(a[d], p) << i
        assert 3*prod(a.values()) % p == (1+pow(2, m, p)) % p
        signal = character(3*(1+pow(2, n, p)), p)
        negative += signal
        if signal and first is None:
            first = p
        row |= signal << len(ds)
        rows += 1
        while row:
            j = row.bit_length()-1
            if j not in basis:
                basis[j] = row
                break
            row ^= basis[j]
    print("root, degree, columns, rank", m, n, len(ds)+1, len(basis))
    print("rows, final prime, direct comparisons", rows, p, checked)
    print("full-product negative signs, first witness", negative, first)


if __name__ == "__main__":
    controls()
    transfer()
