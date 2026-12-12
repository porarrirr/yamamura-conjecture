"""Check the finite-field identities and every second digit with python-flint 0.9.0."""
from math import prod

from flint import fmpz, fmpz_mod_poly_ctx, nmod_poly


def check(p, s, rows):
    """Rows give monic factor, exact order, second digit at 0, bad digits."""
    assert fmpz(p).is_prime() and 1 <= s < p
    x = nmod_poly([0, 1], p)
    h = nmod_poly([pow(j, -1, p) for j in range(1, s + 1)], p)
    lc, factors = h.factor()
    assert lc * prod(f**k for f, k in factors) == h
    odd = []
    for f, _ in factors:
        exponent = p**f.degree() - 1
        while exponent % 2 == 0:
            exponent //= 2
        if x.pow_mod(exponent, f) == 1:
            odd.append(f)
    assert sorted(tuple(map(int, f)) for f in odd) == sorted(rows)
    R = fmpz_mod_poly_ctx(p**2)
    X = R([0, 1])
    prefix = R([0] + [p * pow(j, -1, p) if j % p else pow(j // p, -1, p*p)
                      for j in range(1, s*p + 1)])
    for coeffs, (d, digit, bad) in rows.items():
        f = nmod_poly(list(coeffs), p)
        assert d % 2 and x.pow_mod(d, f) == 1
        assert all(x.pow_mod(d // int(q), f) != 1 for q, _ in fmpz(d).factor())
        F = R(list(coeffs))
        # Raising a lift to p^deg(f) gives its Teichmüller representative mod p².
        y = X.pow_mod(p**f.degree(), F)
        assert y.pow_mod(d, F) == 1
        v = prefix.compose_mod(y, F)
        assert v == p * R(digit)
        zeros = []
        for t in range(p):
            if t:
                v += p * pow(t, -1, p) * y.pow_mod(s*p + t, F)
            if v == 0:
                zeros.append(t)
        assert zeros == bad
    print(f"p={p}, s={s}: odd-order factors and all {p} second digits verified")


if __name__ == "__main__":
    check(71, 55, {
        (21, 1): (35, [44], [49, 60]),
        (65, 1): (35, [20], [45]),
        (46, 1): (5, [9], [51]),
    })
    check(29, 6, {
        (23, 15, 1): (105, [1, 11], []),
        (28, 26, 21, 1): (871, [18, 10, 24], []),
    })
    check(487, 14, {
        (26, 1): (81, [175], []),
        (108, 1): (243, [22], []),
        (249, 1): (81, [94], []),
    })
    check(43, 7, {
        (42, 27, 24, 17, 1, 1): (3500201, [42, 26, 7, 8, 11], []),
    })
    assert fmpz(3500201).is_prime()
    for q, k, p, e, s, j in [(3, 204, 487, 72, 14, 646),
                              (3500201, 123, 43, 985, 7, 5347)]:
        n = q**(2*k)
        assert s*p**e < n < (s+1)*p**e
        assert 6*2**j < 4*n < 7*2**j
        print(f"q={q}, k={k}: simultaneous strict intervals verified")
