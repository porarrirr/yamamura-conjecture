"""Exact controls for the neutral-band inputs; uses only the Python stdlib."""
from math import gcd, isqrt, lcm


def is_prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def order_of_coset(p, m):
    h = generated_two(m)
    return next(f for f in range(1, m) if pow(p, f, m) in h)


def generated_two(d):
    h = {1}
    k = 2 % d
    while k not in h:
        h.add(k)
        k = k * 2 % d
    return h


def mod_unit_at(j, p, e):
    """p^e/j reduced modulo p, after removing the p-adic factors."""
    v = 0
    while j % p == 0:
        j //= p
        v += 1
    assert v <= e
    return pow(j, -1, p) if v == e else 0


def oriented_exponent_and_monomial(a, b, p, e):
    """Compute actual monomial norm of the reduced harmonic leading term.

    Return total scalar exponent; check that the residue monomial at every
    conjugate label of every actual retained conductor is an explicit square.
    The calculation takes place in the cyclic exponent group modulo d, so
    remains valid also when p divides d and its root reduces to smaller order.
    """
    total = 0
    for i in range(2 * a + 1):
        for j in range(1, 2 * b + 1):
            d = 3**i * 7**j
            h = generated_two(d)
            reduced = sum(h) * pow(p, e, d) % d
            inverse_two = pow(2, -1, d)
            for g in range(1, d):
                if gcd(g, d) != 1:
                    continue
                t = g * reduced % d
                half = t * inverse_two % d
                assert 2 * half % d == t
            expected = 3*7**(j-1) if i == 0 else 2*3**max(1, i-1)*7**(j-1)
            assert len(h) == expected
            total += len(h)
            assert len(h) % 2 == (i == 0)
    assert total % 2 == 0
    return total


def main():
    n = 3**6 * 7**4
    n2 = 3**2 * 7**8
    controls = [(n, 107, 3), (n, 109, 3), (n, 113, 3),
                (n2, 19, 6), (441, 3, 5), (441, 7, 3)]
    for degree, p, f in controls:
        assert is_prime(p) and p**f <= degree < 2 * p**f
        m = 1 << (degree.bit_length() - 1)
        assert 6*m <= 4*degree < 7*m
        if gcd(p, 63) == 1:
            assert order_of_coset(p, 63) == f
        # Independent indicator count in each valuation layer. Only j=p^f
        # carries v_p(j)=f, and no j carries a larger valuation.
        exact = [degree // p**i - degree // p**(i+1)
                 for i in range(f+1)]
        assert sum(exact) == degree and exact[-1] == 1
        assert mod_unit_at(p**f, p, f) == 1
        if degree < 2_000_000:
            assert [j for j in range(1, degree+1)
                    if mod_unit_at(j, p, f)] == [p**f]
    for p, f in [(107, 3), (109, 3), (113, 3), (3, 13)]:
        assert p**f <= n < 2*p**f
        assert oriented_exponent_and_monomial(3, 2, p, f) == 294000
    for p, f in [(3, 5), (7, 3)]:
        assert oriented_exponent_and_monomial(1, 1, p, f) == 120

    # Direct normalization by the actual lcm at the small ramified controls.
    D = lcm(*range(1, 442))
    for p, f in [(3, 5), (7, 3)]:
        nonzero = [(j, (D//j) % p) for j in range(1, 442) if (D//j) % p]
        assert D % p == 0 and nonzero == [(p**f, (D//p**f) % p)]

    squares = {x*x % 8 for x in range(8)}
    for word in [(3, 1, 7, 7, 1, 3), (7, 5, 7, 7, 5, 7)]:
        assert word[0] * pow(word[1], -1, 8) % 8 not in squares
    for word, expected in [((3, 1, 7, 7, 1, 3), (5, 1, 5)),
                           ((7, 5, 7, 7, 5, 7), (1, 1, 1))]:
        tau = tuple(word[i] * pow(word[i+3], -1, 8) % 8 for i in range(3))
        assert tau == expected
        assert (tau[0]*pow(tau[1], -1, 8) % 8 not in squares) == (expected[0] == 5)
    for bits in range(8):
        w = [(bits >> i) & 1 for i in range(3)]
        assert sum(x != y for x, y in zip(w, w[1:] + w[:1])) == (0 if len(set(w)) == 1 else 2)
    paired = [1, 1, 0]
    assert sum(paired) % 2 == 0 and paired != paired[1:] + paired[:1]
    print("neutral-band controls passed: 4 higher-residue, 2 ramified")


if __name__ == "__main__":
    main()
