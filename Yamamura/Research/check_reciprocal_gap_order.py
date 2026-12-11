"""Exact checks of the actual short reciprocal trace and resulting order cuts."""
from time import monotonic

from flint import nmod_poly
from sympy import factorint, isprime, n_order, primerange


def symmetric_tail(h, p):
    x = nmod_poly([0, 1], p)
    e = nmod_poly([2 * pow(h, -1, p) % p], p)
    prev, cur = nmod_poly([2], p), x
    for k in range(1, h + 1):
        c = 1 if k == h else (pow(h-k, -1, p) + pow(h+k, -1, p)) % p
        e += c * cur
        prev, cur = cur, x * cur - prev
    assert e.degree() == h and e[h] == 1
    return e


def trace_order(p, d):
    f = int(n_order(p, d))
    return f // 2 if f % 2 == 0 and pow(p, f // 2, d) == d-1 else f


def dense(n, p, conductors):
    g, h = p-n, (p-n)//2
    assert g > 0 and g % 2 == 0 and isprime(p)
    x = nmod_poly([0, 1], p)
    forward = nmod_poly([1] + [pow(i, -1, p) for i in range(1, n+1)], p)
    mod = x**n-1
    inverse = nmod_poly([int(forward[0]+forward[n])] +
                       [int(forward[n-j]) for j in range(1, n)], p)
    # Compare the entire Laurent identity on the torsion ring, not only
    # singular residues or split points. Compute the RHS independently
    # by recurrence in the trace of the universal n-th root.
    trace = x+x**(n-1)
    e = symmetric_tail(h, p)
    rhs = nmod_poly([], p)
    for c in reversed(e.coeffs()):
        rhs = (rhs*trace+int(c)) % mod
    lhs = (pow(x, (-h) % n, mod)*forward + pow(x, h % n, mod)*inverse) % mod
    assert lhs == rhs
    degrees = []
    for d in conductors:
        # Valid for prime-power d, taking the unique proper maximal divisor.
        ell, = factorint(d)
        phi = (x**d-1)//(x**(d//ell)-1)
        support = phi.gcd(forward)
        both = support.gcd(inverse)
        # Use a third construction via the trace vanishing criterion.
        assert both == support.gcd(rhs)
        f, m = int(n_order(g, d)), trace_order(g, d)
        assert g % d == p % d and pow(g, m, d) in (1, d-1)
        assert all(pow(g, j, d) not in (1, d-1) for j in range(1, m))
        if both.degree() > 0:
            assert m <= h and d <= g**m+1
            assert (g**m-1) % d == 0 or (g**m+1) % d == 0
            assert e.degree() >= both.degree()//2
        if f == 2*m:
            assert support == both
        degrees.append((d, f, m, support.degree(), both.degree()))
    assert sum(row[-1] for row in degrees) <= 2*h
    return degrees


def main():
    start = monotonic()
    comparisons = safe = safe_even = arith = 0
    # Exercise the signed-order divisor cut, including q squared.
    for q in primerange(3, 100):
        for d in (q, q*q):
            for gv in range(2, 2*q+1, 2):
                if gv % q == 0:
                    continue
                f = int(n_order(gv, d))
                m = trace_order(gv, d)
                assert f in (m, 2*m)
                assert (gv**m-1) % d == 0 or (gv**m+1) % d == 0
                arith += 1
    for q in primerange(3, 152):
        n = q*q
        candidates = list(primerange(n+1, n+1+3*q))
        if isprime((q-1)//2) and q >= 7:
            for p in candidates:
                if p-n >= q-1:
                    continue
                rows = dense(n, p, (q, n))
                safe += 1
                assert all(row[2] >= (q-1)//2 and row[4] == 0 for row in rows)
                if pow(p % q, (q-1)//2, q) == q-1:
                    safe_even += 1
                    assert all(row[3] == 0 for row in rows)
        for p in candidates[:2] + candidates[-2:]:
            dense(n, p, (q, n))
            comparisons += 1
    # Actual positive reciprocal control from #616: n=21, p=41.
    # The order-7 sector is inert under inversion and is genuinely singular.
    pos = dense(21, 41, (3, 7))
    assert pos[-1] == (7, 2, 1, 2, 2), pos
    # An actual nonreciprocal strict-Q3 collision (#653): the two singular
    # linear roots at n=25,p=31 are not each other's inverses.
    assert dense(25, 31, (5, 25)) == [(5, 1, 1, 2, 0), (25, 5, 5, 0, 0)]
    # Long-gap controls show the Laurent identity does not require g<n.
    for n, ds in [(9, (3, 9)), (25, (5, 25)), (81, (3, 9, 27, 81))]:
        for p in list(primerange(2*n+1, 3*n+50))[:8]:
            dense(n, p, ds)
            comparisons += 1
    print(f"{arith} exact order rows, {comparisons} dense comparisons, "
          f"{safe} safe-prime close comparisons ({safe_even} even-order unit), "
          f"2 retained positive/mixed controls; {monotonic()-start:.3f}s")


if __name__ == "__main__":
    main()
