#!/usr/bin/env python3
"""Exact dyadic block replay and a synthetic fully split paired sign profile.

The computed signs at 2 use actual harmonic values. The odd pairs below
only model local valuations; the code does not assert harmonic vanishing
at the chosen primes.
"""
from math import gcd, lcm
from time import monotonic

from sympy import Poly, Symbol, cyclotomic_poly, divisors, factorint, isprime
from sympy import mobius, primitive_root, totient

X = Symbol("X")
H6 = Poly(4*X + 2*X**2 + 4*X**3 + X**4 + 4*X**5 + 6*X**6, X)


def rat_curve_mod8(d):
    """Literal integer resultant of normalized dyadic polynomial."""
    return int(cyclotomic_poly(d, X, polys=True).resultant(H6)) % 8


def actual_mod8(n, d, L):
    coeff = [0] * d
    coeff[0] = L % 8
    for j in range(1, n+1):
        coeff[j % d] = (coeff[j % d] + L//j) % 8
    actual = Poly.from_list(coeff[::-1], X)
    return int(cyclotomic_poly(d, X, polys=True).resultant(actual)) % 8


def closed_curve_mod8(d):
    # Ramanujan c_d(3), computed from the divisor sum.
    c = sum(int(k * mobius(d // k)) for k in divisors(gcd(d, 3)))
    return (1 + 4 * (c + int(mobius(d)))) % 8


def exceptional(d):
    u = d
    j = 0
    while u % 3 == 0:
        u //= 3
        j += 1
    return j in (1, 2) and mobius(u) != 0


def bmul(a, b, f):
    out = 0
    high = 1 << (f.bit_length() - 1)
    while b:
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a & high:
            a ^= f
    return out


def bpow(a, k, f):
    out = 1
    while k:
        if k & 1:
            out = bmul(out, a, f)
        a = bmul(a, a, f)
        k >>= 1
    return out


def btrace(a, f):
    out = 0
    for _ in range(f.bit_length() - 1):
        out ^= a
        a = bmul(a, a, f)
    assert out in (0, 1)
    return out


def orbit_dyadic(n, c, d, kind):
    """Take traces over the actual dyadic residue orbits in F_2[X]/Phi_d."""
    M = 1 << (n.bit_length() - 1)
    eps = 0
    for Q, mult in Poly(cyclotomic_poly(d, X), X, modulus=2).factor_list()[1]:
        assert mult == 1
        f = sum(int(a % 2) << k for (k,), a in Q.terms())
        z = 2  # class of X, irreducible factors here have degree at least 2
        size = 1 << Q.degree()
        assert bpow(z, d, f) == 1
        x = bpow(z, M % d, f)
        lam_a = c ^ x ^ bpow(x, size - 2, f)
        if kind == "minus":
            lam_b = bmul(z, bpow(1 ^ z, size - 2, f), f)
        elif kind == "plus":
            lam_b = bmul(z, bpow(1 ^ bmul(z, z, f), size - 2, f), f)
        elif kind == "neg":
            lam_b = 1
        else:
            raise ValueError(kind)
        eps ^= btrace(bmul(lam_a, lam_b, f), f)
    return eps


TESTS = ((3,"two"), (57,"two"), (19,"minus"), (3,"minus"),
         (57,"minus"), (171,"plus"), (9,"minus"), (171,"neg"), (19,"plus"),
         (0,"minus"))


def target_bits(n):
    M = 1 << (n.bit_length() - 1)
    assert 6*M <= 4*n < 7*M
    L = lcm(*range(1, n + 1))
    c = (L//M - 1)//2 % 2
    h = 0
    for i, (d, kind) in enumerate(TESTS):
        if d == 0:
            # The global uniformizer over all conductors; the large-order
            # trace leaves the closed Ramanujan sum after inverse pairing.
            bit = sum(int(mobius(e)) + c*int(totient(e))//2
                      for e in divisors(n)[1:]) % 2
            assert bit == 1
        elif kind == "two":
            bit = int(rat_curve_mod8(d) == 5)
        else:
            bit = orbit_dyadic(n, c, d, kind)
            expect = (int(mobius(d)) + c*int(totient(d))//2) % 2 if kind == "minus" else 0
            assert bit == expect
        h |= bit << i
    return h


def row_pool(p, n, ds):
    """Rows are differences of evaluations at two distinct allowed sites."""
    g = int(primitive_root(p))
    half = (p - 1)//2

    def label(d, a):
        z = pow(g, (p-1)//d*a, p)
        assert pow(z, d, p) == 1
        assert all(pow(z, d//q, p) != 1 for q in factorint(d))
        bits = 0
        for i, (e, kind) in enumerate(TESTS):
            if d == e or e == 0:
                b = {"two":2, "minus":1-z, "plus":1+z, "neg":-1}[kind]
                assert b % p
                bits |= (pow(b, half, p) == p-1) << i
        return bits

    hits = [d for d in ds if any(d == e or e == 0 for e, _ in TESTS)]
    paired = {d for d in ds if exceptional(d) and
              (d in hits or (3*d if d % 9 else d//3) in hits)}
    relevant = set(hits) | paired
    by_d = {d: {a: label(d, a) for a in range(1, d) if gcd(a, d) == 1}
            for d in sorted(relevant)}
    rows = {}
    for d, vals in by_d.items():
        for a, u in vals.items():
            b = 1
            v = vals[b]
            if a != b and u != v:
                rows.setdefault(u ^ v, (p,g,d,a,d,b,u ^ v))
        if exceptional(d) and d % 9 and 3*d in by_d:
            other = by_d[3*d]
            for a, u in vals.items():
                for b, v in other.items():
                    if u != v:
                        rows.setdefault(u ^ v, (p,g,d,a,3*d,b,u ^ v))
    return rows


def synthesize(n, h):
    ds = divisors(n)[1:]
    states = {0: []}
    for k in range(1, 500):
        p = 1+k*n
        if not isprime(p):
            continue
        rows = row_pool(p, n, ds)
        updates = {}
        for prior, path in states.items():
            for bit, rec in rows.items():
                updates.setdefault(prior ^ bit, path + [rec])
        for want, path in updates.items():
            states.setdefault(want, path)
        if h in states:
            return states[h]
    raise AssertionError("finite search did not find the promised profile")


def validate(n, h, cert):
    ds = divisors(n)[1:]
    assert len(cert) <= len(TESTS)
    seen = set()
    total = 0
    for p, g, d, a, e, b, row in cert:
        assert p > n and p % n == 1 and p not in seen and isprime(p)
        assert d in ds and e in ds and gcd(a,d)==gcd(b,e)==1
        assert ((d==e and a!=b) or (e==3*d and d % 9 and exceptional(d)))
        seen.add(p)
        assert pow(g,p-1,p) == 1 and all(pow(g,(p-1)//q,p) != 1 for q in factorint(p-1))
        x, y = pow(g, (p-1)//d*a, p), pow(g, (p-1)//e*b, p)
        # Independent direct field evaluation at the two given sites.
        def test_value(conductor, z, target, kind):
            if target != 0 and conductor != target:
                return 1
            if kind == "two":
                return 2
            if kind == "neg":
                return p-1
            if kind == "plus":
                return (1+z) % p
            return (1-z) % p
        actual = 0
        for i,(target, kind) in enumerate(TESTS):
            val = test_value(d,x,target,kind) * test_value(e,y,target,kind) % p
            assert val
            actual |= (pow(val,(p-1)//2,p)==p-1)<<i
        assert actual == row
        total ^= row
    assert total == h


def hasse_replay(cert):
    """Explicit p-square determinant with a tunable first Hasse sign."""
    U = V = 1
    for i, (p,g,d,a,e,b,row) in enumerate(cert):
        def leg(x):
            assert x % p
            return 1 if pow(x % p, (p-1)//2, p) == 1 else -1
        # Mark two sites as p and p*u, take the compensating unit 1/u
        # at a third site of the same component (all others have unit 1).
        wanted_u = -1 if i == 0 else 1
        u = 1 if leg(-1) == wanted_u else g
        x = pow(g, (p-1)//d*a, p)
        y = pow(g, (p-1)//e*b, p)
        assert u*pow(u,-1,p) % p == 1
        epsilon_u = leg(-u)
        epsilon_v = leg(-u*(1-x)*(1-y))
        assert epsilon_u == wanted_u
        assert (epsilon_u != epsilon_v) == bool(row & 512)
        U *= epsilon_u
        V *= epsilon_v
    assert (U,V) == (-1,1)
    return U,V


if __name__ == "__main__":
    from warnings import filterwarnings
    from sympy.utilities.exceptions import SymPyDeprecationWarning
    filterwarnings("ignore",category=SymPyDeprecationWarning)
    t = monotonic()
    n = 57**2
    ds = set(range(3, 402, 2)) | set(divisors(n)[1:])
    for d in sorted(ds):
        v = rat_curve_mod8(d)
        assert v == closed_curve_mod8(d) == (5 if exceptional(d) else 1)
    original = 0
    for n0 in (25, 49, 441, n):
        M = 1 << (n0.bit_length()-1)
        assert 6*M <= 4*n0 < 7*M
        L0 = lcm(*range(1,n0+1))
        for d in divisors(n0)[1:]:
            if d <= 200:
                assert actual_mod8(n0,d,L0) == closed_curve_mod8(d)
                original += 1
    h = target_bits(n)
    cert = synthesize(n, h)
    validate(n, h, cert)
    print(f"{len(ds)} exact dyadic norms and {original} original-coefficient controls; target {h}; {len(cert)} distinct split-prime pairs")
    print("p, primitive generator, conductor, exponent, conductor, exponent, binary row:")
    for r in cert:
        print(*r)
    # Both independent dyadic 2-probes require a cross-conductor pair.
    assert h & 3 == 3
    assert all((r[-1] & 3) == 0 for r in cert if r[2] == r[4])
    print("Simultaneous synthetic Hasse products:", hasse_replay(cert))
    print(f"Replay {monotonic()-t:.2f} s")
