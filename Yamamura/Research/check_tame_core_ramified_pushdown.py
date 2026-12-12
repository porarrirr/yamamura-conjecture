#!/usr/bin/env python3
"""Exact finite residues for the ramified pushdown article, with python-flint."""
from math import gcd
from flint import nmod_poly


def leading(n, p):
    e, P = 0, 1
    while P * p <= n:
        e, P = e + 1, P * p
    X = nmod_poly([0, 1], p)
    H = nmod_poly([0] + [pow(j, -1, p) for j in range(1, n // P + 1)], p)
    return X, H, e


def cyclo_valuation(n, p):
    a = 0
    while n % p == 0:
        n, a = n // p, a + 1
    return a, n


def chi(p, x):
    r = pow(x % p, (p - 1) // 2, p)
    assert r in (1, p - 1)
    return 1 if r == 1 else -1


def strict_q3(n):
    M = 1 << (n.bit_length() - 1)
    return 6 * M < 4 * n < 7 * M


def resultant_regular(m, X, H, collision):
    D = (X - 1) * collision
    # H*D retains one full quotient modulo H, even at repeated roots.
    Q, remainder = divmod(X.pow_mod(m, H * D) - 1, D)
    assert remainder.is_zero()
    assert Q.gcd(H).degree() == 0
    extra = m - D.degree() - Q.degree()
    p = int(H.modulus())
    r = (int(Q.resultant(H)) * pow(int(H.leading_coefficient()), extra, p)
         * pow(-1, extra * H.degree(), p)) % p
    return r


def split_precision(n, p, e, root, precision):
    mod = p**precision
    # Frobenius lifts the residue to the unique prime-to-p torsion lift.
    z = pow(root, p**(precision - 1), mod)
    assert pow(z, p - 1, mod) == 1
    assert e + 1 >= precision
    total = p**e
    for j in range(precision):
        ph = p**(e - j)
        # z**ph == z throughout a degree-one Teichmueller place.
        assert pow(z, ph, mod) == z
        total += p**j * sum(pow(z, a, mod) * pow(a, -1, mod)
                            for a in range(1, n // ph + 1) if a % p)
    return total % mod


def ramified_case(s, p, roots, expected):
    n = s*s
    assert strict_q3(n)
    a, m = cyclo_valuation(n, p)
    X, H, e = leading(n, p)
    collision = H.gcd(X.pow_mod(m, H) - 1)
    wanted = nmod_poly([1], p)
    for r in roots:
        wanted *= X - r
    assert collision == wanted and all(r != 1 for r in roots)
    assert H(1) != 0 and e - a + 1 >= 1
    assert split_precision(n, p, e, 1, 2) % p != 0
    angular = []
    for r in roots:
        assert pow(r, m, p) == 1
        raw = split_precision(n, p, e, r, 2)
        assert raw % p == 0 and raw > 0
        angular.append(raw // p)
    regular = resultant_regular(m, X, H, collision)
    # Independently materialize the quotient by the stationary factor.
    G = (X**m - 1) // ((X - 1) * collision)
    assert int(G.resultant(H)) == regular
    x, y = angular
    leading_unit = regular * x * y % p
    signs = (chi(p, -x*y), chi(p, -x*y*(1-roots[0])*(1-roots[1])))
    assert (tuple(angular), regular, leading_unit, signs) == expected
    assert chi(p, leading_unit) == 1
    order = lambda y: next(j for j in range(1, p) if pow(y, j, p) == 1)
    projection = [(r, order(r) // gcd(order(r), s)) for r in roots]
    word = lambda b: chi(p, (1-pow(projection[0][0], b*projection[0][1], p))
                           *(1-pow(projection[1][0], b*projection[1][1], p)))
    # Full valuation in both original harmonic determinants; clearing denominators
    # back to F_n changes this by an even integer.
    return p**a * len(roots), word, [order(r) for r in roots]


def simple_unit(s, p, expected):
    assert s % p
    X, H, _ = leading(s*s, p)
    assert H.gcd(X.pow_mod(s*s, H) - 1).degree() <= 1
    r = resultant_regular(s*s, X, H, nmod_poly([1], p))
    assert r == expected and chi(p, r) == -1


def main():
    v, word, orders = ramified_case(30081, 37, [34, 33], ((26, 2), 32, 36, (-1, 1)))
    assert v == 2738 and orders == [9, 9]
    assert all(word(b) == 1 for b in (1, 2))  # each pushed order is 3
    simple_unit(30081, 7, 5)

    v, word, orders = ramified_case(3591, 19, [17, 7], ((18, 4), 8, 6, (1, 1)))
    assert v == 722 and orders == [9, 3] and gcd(4, 3591) == 1
    assert (word(1), word(4)) == (1, -1)
    simple_unit(3591, 11, 6)
    print("Two exact ramified local-square controls, both Hasse signs, corrections, and independent nonsquare units verified.")

def pure_trace_diagonal(p, j, d, u, precision=10):
    """Exact diagonal depths/units for u*(1-z)^d on Q_p(z), z order p^j."""
    from math import comb
    P, prev = p**j, p**(j-1)
    rank = P-prev
    mod = p**precision

    def trace_power(k):
        return rank if k % P == 0 else -prev if k % prev == 0 else 0

    moments = [sum(u*(-1)**b*comb(d, b)*trace_power(i+b) for b in range(d+1)) % mod
               for i in range(2*rank-1)]
    matrix = [[moments[i+k] for k in range(rank)] for i in range(rank)]
    diag = []
    while matrix:
        n = len(matrix)
        level = 0
        while level < precision:
            pm = p**(level+1)
            position = next(((i, k) for i in range(n) for k in range(i, n)
                             if matrix[i][k] % pm), None)
            if position is not None:
                break
            level += 1
        assert position is not None and level < precision-1
        i, j0 = position
        if i != j0:
            # Only needed if every diagonal is divisible by the next power.
            if matrix[i][i] % pm == 0 and matrix[j0][j0] % pm == 0:
                matrix[i] = [(a+b) % mod for a, b in zip(matrix[i], matrix[j0])]
                for row in matrix:
                    row[i] = (row[i]+row[j0]) % mod
            elif matrix[i][i] % pm == 0:
                i = j0
        order = [i] + [k for k in range(n) if k != i]
        matrix = [[matrix[k][l] for l in order] for k in order]
        div = p**level
        unit = matrix[0][0] // div
        assert unit % p
        diag.append((level, unit % p))
        inv = pow(unit, -1, mod // div)
        t = [(x // div)*inv % (mod//div) for x in matrix[0]]
        matrix = [[(matrix[k][l]-t[k]*matrix[0][l]) % mod for l in range(1, n)]
                  for k in range(1, n)]
    return diag


def quadratic_data(p, diagonal):
    v = sum(x for x, _ in diagonal)
    u = 1
    eps = 1
    for i, (di, ui) in enumerate(diagonal):
        u = u*ui % p
        for dj, uj in diagonal[:i]:
            eps *= chi(p, (-1)**(di*dj) * pow(ui, dj, p) * pow(uj, di, p))
    return (v % 2, chi(p, u)), eps


def verify_pure():
    from itertools import product
    from functools import lru_cache
    diag = lru_cache(maxsize=None)(pure_trace_diagonal)
    rows = 0
    witnessed = False
    for p, a in ((3, 2), (5, 2), (7, 2), (3, 4)):
        nu = next(k for k in range(2, p) if chi(p, k) == -1)
        if a == 2:
            cases = product(product(range(4), (1, nu)), repeat=2)
        else:
            cases = (((2, 1), (1, 1), (4, nu), (1, 1)),
                     ((1, 1), (2, nu), (2, 1), (0, 1)),
                     ((2, 1), (3, nu), (0, nu), (1, nu)),
                     ((3, nu), (3, nu), (3, nu), (3, nu)))
        for case in cases:
            U, V = [], []
            predicted_ratio = 1
            T = sum(d for d, _ in case) % 2
            for j, (d, u) in enumerate(case, 1):
                U.extend(diag(p, j, d, u))
                V.extend(diag(p, j, d+1, u))
                predicted_ratio *= chi(p, u)
            predicted_ratio *= chi(p, (-1)**T)
            det_u, eps_u = quadratic_data(p, U)
            det_v, eps_v = quadratic_data(p, V)
            assert det_u == det_v == (T, 1)
            assert eps_u*eps_v == predicted_ratio
            witnessed |= T == 0 and predicted_ratio == -1
            rows += 1
    assert witnessed
    return rows

def valunit(x, p):
    assert x
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v, x % p


def harmonic_pure_replay(p, a, m, precision):
    """Calculate all normalized pure critical values in the Eisenstein basis."""
    n = p**a*m
    e = leading(n, p)[2]
    mod = p**precision
    X = nmod_poly([0, 1], mod)
    coeff = [0]*p**a
    harmon_m = sum(p**(e-a-valunit(i, p)[0]) *
                  pow(i//p**valunit(i, p)[0], -1, mod)
                  for i in range(1, m+1)) % mod
    for j in range(e+1):
        pp = p**j
        for k in range(1, n//pp+1):
            if k % p:
                index = (k*pp) % len(coeff)
                coeff[index] = (coeff[index]+p**(e-j)*pow(k, -1, mod)) % mod
    coeff[0] = (coeff[0]+p**e) % mod
    W = sum(coeff) % mod
    w, c = valunit(W, p)
    assert (w > e-a+1) == (harmon_m % p**(e-a+2) == 0)

    def angular(poly, ej):
        moments = []
        for i, value in enumerate(poly):
            if value:
                v, u = valunit(int(value), p)
                moments.append((v*ej+i, u*(-1)**v % p))
        result = min(moments)
        assert result[0] < precision*ej
        return result

    bits, rows, deep = [], 0, 0
    for j in range(1, a+1):
        P, prev = p**j, p**(j-1)
        Q = [0]*P
        for i, x in enumerate(coeff):
            Q[i%P] = (Q[i%P]+x) % mod
        phi = sum((X**(k*prev) for k in range(p)), nmod_poly([], mod))
        eps = (p-1)*prev
        assert phi.degree() == eps
        phi = phi(1-X)
        value = nmod_poly(Q, mod)(1-X) % phi
        difference = (value-W) % phi
        K = e+a-2*j+1
        expect_diff = K*eps+prev, (-1)**K*m % p
        assert angular(difference, eps) == expect_diff, (p, a, m, j)
        if w > K:
            assert angular(value, eps) == expect_diff
            deep += 1
        else:
            assert angular(value, eps) == (w*eps, c*(-1)**w % p)
        bits.append(chi(p, angular(value, eps)[1]))
        rows += 1
    # For square tame degree, the angular product has the extra simplification.
    if m in [1, 9, 25, 49, 81, 121, 169, 16, 100]:
        from math import prod
        observed = prod(bits)*chi(p, (-1)**deep)
        expected = chi(p, (-1)**(w+e)*c)**deep
        assert observed == expected
    return rows, deep


def verify_actual_pure():
    rows = deep = 0
    for p, a, data in ((3, 2, [1, 25, 49, 169]),
                       (3, 4, [1, 25, 49]),
                       (5, 2, [1, 4, 9, 49, 81, 121]),
                       (7, 2, [1, 6, 9, 25, 81]),
                       (11, 2, [1, 7, 10, 49, 81, 169]),
                       (13, 2, [1, 12, 25, 81, 121]),
                       (17, 2, [1, 16, 100, 121])):
        for m in data:
            x, y = harmonic_pure_replay(p, a, m, max(10, leading(p**a*m, p)[2]+a+1))
            rows, deep = rows+x, deep+y
    assert deep
    return rows, deep

def mixed_harmonic_replay(p, a, m, split_y, h_expected, N=8):
    """Replay both tame and wild values, optionally over the unramified μ3 field."""
    from math import comb
    n = p**a*m
    e = leading(n, p)[2]
    mod = p**N
    X = nmod_poly([0, 1], mod)
    R = nmod_poly([0, 1], p)
    O = p**a
    f = 2 if split_y is None else 1
    if f == 2:
        assert (p % 3, m % 3) == (2, 0)
        cycl = R**2+R+1
        y_res = R
        y_pows = [(1, 0), (0, 1), (-1, -1)]
    else:
        z = pow(split_y, p**(N-1), mod)
        d = next(k for k in range(1, p) if pow(split_y, k, p) == 1)
        assert m % d == 0 and pow(z, d, mod) == 1
        y_pows = [(pow(z, i, mod),) for i in range(d)]
        cycl = R - split_y
        y_res = nmod_poly([split_y], p)
    coeffs = [[0]*O for _ in range(f)]
    coeffs[0][0] = p**e
    for j in range(e+1):
        P = p**j
        mul = p**(e-j)
        for u in range(1, n//P+1):
            if u%p == 0:
                continue
            k = P*u
            v = mul*pow(u, -1, p**(N-e+j))
            idx = k%O
            for t, yz in enumerate(y_pows[k%len(y_pows)]):
                coeffs[t][idx] = (coeffs[t][idx]+v*yz) % mod
    W = [sum(c)%mod for c in coeffs]
    w = min(valunit(x, p)[0] for x in W if x)
    expected_y_unit = [int(x//p**w) % p for x in W]
    assert all(x%p**w==0 for x in W)
    rows = 0
    for j in range(1, a+1):
        P = p**j
        prev = P//p
        ej = P-prev
        phi = sum((X**(k*prev) for k in range(p)), nmod_poly([], mod))(1-X)
        A = []
        for v in coeffs:
            Q = [0]*P
            for i, u in enumerate(v):
                Q[i%P] = (Q[i%P]+u) % mod
            A.append(nmod_poly(Q, mod)(1-X) % phi)

        def angular(polys):
            pos = min(valunit(int(c),p)[0]*ej+i
                      for poly in polys for i, c in enumerate(poly) if c)
            r, i = divmod(pos, ej)
            assert r<N
            scale = p**r
            v = [(-1)**r*(int(poly[i])//scale) % p for poly in polys]
            return pos, nmod_poly(v, p) % cycl

        L = e+a-2*j+2
        Y = y_res.pow_mod(prev, cycl)
        C = (Y.pow_mod(p, cycl)-1) % cycl
        char_poly_expansions = [
            sum((Y.pow_mod(b, cycl)*(((-1)**(h+1))*comb(b, h)*
                                     pow(b*b, -1, p)) for b in range(1,p)),
                nmod_poly([], p)) % cycl for h in range(1,4)
        ]
        h = next(i+1 for i, u in enumerate(char_poly_expansions) if not u.is_zero())
        assert h==h_expected
        angular_coefficient = (char_poly_expansions[h-1] * ((-1)**L*m)
                               * C.pow_mod(p**f-2, cycl)) % cycl
        observed = angular([v-x for v, x in zip(A, W)])
        expected = ej*L+h*prev, angular_coefficient
        assert observed == expected, (p,a,m,split_y,j,observed,expected)
        expected_full = (w*ej, nmod_poly([(-1)**w*z for z in expected_y_unit],p)) if w<=L else expected
        assert angular(A)==expected_full
        rows+=1
    return rows


def verify_mixed():
    tests=((7,2,9,2,1), (11,2,9,None,2), (59,2,841,48,3))
    return sum(mixed_harmonic_replay(*test) for test in tests)


if __name__ == "__main__":
    main()
    print(f"{verify_pure()} independently diagonalized pure-fibre Hasse pairs verified.")
    print("%d actual harmonic pure-fibre leading terms, including %d odd depths." % verify_actual_pure())
    print(f"{verify_mixed()} mixed wild-fibre leading terms in all three finite-log cases.")
