"""Integer tests for top-odd-order.md. Run with assertions enabled."""

from collections import Counter
from fractions import Fraction
from math import gcd, isqrt, lcm, prod

from sympy import Poly, cyclotomic_poly, factorint, integer_nthroot, symbols


def divisors(factors):
    result = [1]
    for r, e in factors.items():
        result = [d * r**j for d in result for j in range(e + 1)]
    return sorted(result)


def primes(n):
    table = bytearray(b'\x01') * (n + 1)
    for d in range(2, isqrt(n) + 1):
        if table[d]:
            table[d*d::d] = bytes(1 + (n - d*d) // d)
    return [i for i in range(2, n + 1) if table[i]]


def order(x, n, phi, factors):
    f = phi
    for r in factors:
        while f % r == 0 and pow(x, f // r, n) == 1:
            f //= r
    return f


def small_groups():
    # Check the cyclic-kernel sum independently by enumerating the unit group.
    tests = units = 0
    for m in range(3, 102, 2):
        n = m*m
        fac = factorint(m)
        R = prod(fac)
        W = n // R
        phi_r = prod(r - 1 for r in fac)
        phi = W * phi_r
        qs = factorint(phi)
        table = Counter()
        buckets = set()
        for x in range(1, n):
            if gcd(x, n) != 1:
                continue
            f = order(x, n, phi, qs)
            h = gcd(f, W)
            tag = (x % R, h, x*h // n)
            assert tag not in buckets
            buckets.add(tag)
            table[x % R, f] += 1
        assert len(buckets) == phi
        units += phi
        for u in divisors(dict.fromkeys(fac, 1)):
            def allowed(a):
                return all(u % r == 0 or pow(a, (r-1) // ((r-1) & -(r-1)), r) == 1
                           for r in fac)
            lhs = sum(Fraction(c, f) for (a, f), c in table.items() if allowed(a))
            rhs = 0
            for a in range(1, R):
                if gcd(a, R) != 1 or not allowed(a):
                    continue
                g = order(a, R, phi_r, qs)
                gamma = gcd(W, g)
                rhs += Fraction(gamma, g) * prod(1 + j*Fraction(r-1, r)
                                                 for r, j in factorint(W // gamma).items())
            assert lhs == rhs
            tests += 1
    print("units, harmonic sums", units, tests)


def small_resultants():
    x = symbols("x")
    tests = 0
    hits = []
    for m in range(3, 26, 2):
        n = m*m
        L = lcm(*range(1, n+1))
        a = Poly.from_list([L//i for i in range(n, 0, -1)] + [L], gens=x)
        phi = m * prod(r**(e-1)*(r-1) for r, e in factorint(m).items())
        for d in divisors(factorint(n)):
            if d == 1 or n//d > 49:
                continue
            c = cyclotomic_poly(d, x, polys=True)
            if c.degree() > 110:
                continue
            z = int(c.resultant(a.rem(c)))
            assert z > 0
            tests += 1
            for p in primes(n):
                if n % p == 0:
                    continue
                v = 0
                while z % p == 0:
                    v += 1
                    z //= p
                if not v:
                    continue
                f = order(p, d, phi, factorint(phi))
                F = order(p, n, phi, factorint(phi))
                assert v % f == 0 and f*p < n and F % f == 0 and F//f <= n//d
                if v % 2:
                    assert f % 2
                    g = order(p, prod(factorint(m)), phi, factorint(phi))
                    assert p*F**2 < 2*(n//d*g)**2*n
                    hits.append((n, d, p, v))
    print("actual resultants, odd valuations away from n", tests, hits)


EXP = {3: 28, 5: 20, 7: 16}
N = prod(r**e for r, e in EXP.items())
B = 2500
ORDERS = divisors({r: e-1 for r, e in EXP.items()})
COFACTORS = [b for b in ORDERS if b <= B]
TAME_DIVISORS = divisors(dict.fromkeys(EXP, 1))


def candidates():
    # Order F divides W=N/105. Lift the three possible residues on the tame part.
    lifts = [0]
    for r, e in EXP.items():
        q = r**e
        a = N//q * pow(N//q, -1, q)
        lifts = [(t + a*pow(x, q//r, q)) % N for t in lifts
                 for x in range(1, r) if pow(x, 3, r) == 1]
    assert len(lifts) == 3 and all(pow(t, 3, N) == 1 for t in lifts)
    assert B < min(r**e for r, e in EXP.items())
    result = set(EXP)
    checked = 0
    for F in ORDERS:
        z = N//F
        for t in lifts:
            g = 1 if t == 1 else 3
            if F % g:
                continue
            # F/f divides b and F/g. Use the largest possible such divisor.
            s = max(b for b in COFACTORS if F//g % b == 0)
            limit = min(s*z, 2*(g*s)**2*z//F)
            for p in range(t % z, limit+1, z):
                checked += 1
                # Only necessary tests. A surviving composite is harmless.
                if p < 3 or p % 2 == 0 or pow(2, p-1, p) != 1:
                    continue
                if pow(p, F, N) != 1 or any(F % r == 0 and pow(p, F//r, N) == 1 for r in EXP):
                    continue
                result.add(p)
    print("orders, lengths, candidates scanned, retained including 3,5,7",
          len(ORDERS), len(COFACTORS), checked, len(result))
    return sorted(result)


def second_row(p):
    # For the symbol of Φ_d(−2) a nonzero denominator may be multiplied instead.
    parts = []
    for b in COFACTORS:
        v = 1
        for j in TAME_DIVISORS:
            v = v * (pow(-2, N//b//j, p) - 1) % p
        parts.append(v)
    return parts + [3 * (1 + pow(2, N, p)) % p]


def test_band(band, twists, pool):
    cols = len(twists) if band == 1 else len(COFACTORS) + 1
    basis = {}
    rows = skipped = 0
    for p in pool:
        if not band*p**6 <= N < (band+1)*p**6:
            continue
        values = twists if band == 1 else second_row(p)
        if any(x % p == 0 for x in values):
            skipped += 1
            continue
        rows += 1
        row = 0
        for v in values:
            s = pow(v % p, (p-1)//2, p)
            assert s == 1 or s == p-1
            row = (row << 1) | (s == p-1)
        if row:
            while row:
                pivot = row.bit_length()
                if pivot not in basis:
                    basis[pivot] = row
                    break
                row ^= basis[pivot]
        if len(basis) == cols:
            print("band, rank, rows, skipped, last prime", band, cols, rows, skipped, p)
            return
    raise ValueError((band, len(basis), cols))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    assert isqrt(N)**2 == N and 6 << 133 <= N < 7 << 133
    small_groups()
    small_resultants()
    twists = candidates()
    pool = primes(int(integer_nthroot(N, 6)[0]))
    test_band(1, twists, pool)
    test_band(2, twists, pool)
