"""Exact finite checks for pointwise-conductor-rank.md. Standard library only."""

from functools import lru_cache
from math import gcd, isqrt, lcm, prod


def divisors(n):
    return [j for j in range(1, n + 1) if n % j == 0]


def prime(n):
    return n > 1 and all(n % k for k in range(2, isqrt(n) + 1))


def units(n):
    return [j for j in range(1, n) if gcd(j, n) == 1]


def primitive_root(n):
    h = len(units(n))
    return next(g for g in units(n) if len({pow(g, i, n) for i in range(h)}) == h)


@lru_cache(None)
def phi_poly(n):
    # Divide X^n - 1 by all earlier monic cyclotomic polynomials.
    f = [-1] + [0] * (n - 1) + [1]
    for d in divisors(n)[:-1]:
        g = phi_poly(d)
        out = [0] * (len(f) - len(g) + 1)
        for i in reversed(range(len(out))):
            out[i] = f[i + len(g) - 1]
            for j, u in enumerate(g):
                f[i + j] -= u * out[i]
        assert not any(f)
        f = out
    return f


def reduce_poly(f, D):
    f = f.copy()
    poly = phi_poly(D)
    h = len(poly) - 1
    for i in range(len(f) - 1, h - 1, -1):
        if f[i]:
            for j in range(h):
                f[i - h + j] -= f[i] * poly[j]
    return f[:h]


def orbit_norm(f, D, Q):
    """Evaluate the exact relative product in Z[X]/Phi_D via cyclic folds."""
    out = [1] + [0] * (D - 1)
    for u in units(D):
        if (u - 1) % Q:
            continue
        new = [0] * D
        for j, v in enumerate(f):
            if v:
                for i, w in enumerate(out):
                    new[(i + u * j) % D] += v * w
        out = new
    return reduce_poly(out, D)


def product_test(n, D, Q):
    L = lcm(*range(1, n + 1))
    r = sum((u - 1) % Q == 0 for u in units(D))
    f = [L] + [0] * (D - 1)
    for j in range(1, n + 1):
        f[j % D] += L // j
    b = orbit_norm(f, D, Q)
    beta = orbit_norm([2, 1], D, Q)
    y_exp = sum(u for u in units(D) if (u - 1) % Q == 0) % D
    assert y_exp * Q % D == 0
    if Q == 1:
        assert b[0] > 0 and not any(b[1:])
        assert beta[0] == sum(v * (-2)**i for i, v in enumerate(phi_poly(D)))
        assert not any(beta[1:])
    counts = [0, 0]
    for p in range(n // 3 + 1, n):
        if not prime(p):
            continue
        first = 2 * p > n
        scalar = pow(L // (p if first else 2 * p), r, p)
        actual = [0] * D
        for i, v in enumerate([1] if first else beta):
            actual[(p * (i + y_exp)) % D] += scalar * v
        rhs = reduce_poly(actual, D)
        assert all((u - v) % p == 0 for u, v in zip(b, rhs))
        counts[0 if first else 1] += 1
    return counts


def isolate(D, Q):
    """Check all conjugates and every smaller conductor at an order-D place."""
    ell = {15: 331, 21: 5419, 27: 87211, 45: 18837001, 81: 163}[D]
    assert prime(ell) and pow(-2, D, ell) == 1
    assert all(pow(-2, k, ell) != 1 for k in range(1, D))
    for u in units(Q):
        # At this place zeta_D is (-2)^w and u is the vanishing conjugate.
        w = next(i for i in units(D) if (i * u - 1) % Q == 0)
        products = {
            j: prod((2 + pow(-2, w * i, ell)) % ell
                    for i in units(D) if i % Q == j) % ell
            for j in units(Q)
        }
        assert [j for j, v in products.items() if v == 0] == [u]
    return len(units(Q))


def faithful_test(Q):
    h = len(units(Q))
    d = len(units(h))
    g = primitive_root(Q)
    delta = [1] + [0] * (h - 1)
    for ell in divisors(h):
        if prime(ell):
            delta = [a - delta[i - h // ell] for i, a in enumerate(delta)]
    assert sum(delta) == 0
    assert sum(abs(v) for v in delta) == 2**sum(prime(p) for p in divisors(h))
    for w in divisors(h):
        assert any(reduce_poly(delta, w)) == (w == h)
    for p in units(Q):
        order = next(i for i in divisors(h) if pow(p, i, Q) == 1)
        row = [int(pow(g, i, Q) in {pow(p, j, Q) for j in range(order)})
               for i in range(h)]
        filtered = [sum(a * row[i - j] for j, a in enumerate(delta))
                    for i in range(h)]
        assert any(filtered) == (p == 1)
    assert d == len(phi_poly(h)) - 1
    return h


def main():
    cases = [(25, 5, 1), (25, 25, 1), (49, 49, 7), (81, 81, 9),
             (81, 27, 3), (81, 9, 1), (225, 15, 3), (225, 45, 5),
             (225, 75, 25), (225, 225, 25), (441, 21, 3), (441, 63, 7)]
    bands = [product_test(*case) for case in cases]
    isolated = sum(isolate(D, Q) for D in (15, 21, 27, 45, 81)
                   for Q in (3, 5, 7, 9, 27, 81) if D % Q == 0)
    actions = sum(faithful_test(Q) for Q in (3, 5, 7, 9, 11, 13, 25, 27, 49, 81))
    assert sum(v * (-2)**i for i, v in enumerate(phi_poly(3))) == 3
    print(f"{len(cases)} norm cases, {sum(x for x, _ in bands)} first-band and "
          f"{sum(y for _, y in bands)} second-band reductions, "
          f"{isolated} conjugate isolations, {actions} decomposition groups")


if __name__ == "__main__":
    main()
