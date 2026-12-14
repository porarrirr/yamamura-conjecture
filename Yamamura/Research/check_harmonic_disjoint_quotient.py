"""Exact checks for harmonic-disjoint-quotient.md. No search for large divisors."""
from collections import defaultdict
from decimal import Decimal, localcontext
from math import gcd, isqrt, lcm, prod
from platform import machine, python_version, system

import flint
from flint import fmpz_poly as Poly


def is_prime(p):
    return p >= 2 and all(p % j for j in range(2, isqrt(p) + 1))


def reduce_power(f, q, n):
    # The monic relation is sum X^(j*n/q) for 0 <= j < q.
    d, step = n - n // q, n // q
    a = [0] * n
    for i, t in enumerate(f):
        a[i % n] += t
    return [a[i] - a[d + i % step] for i in range(d)]


def data(q):
    n, d = q * q, q * (q - 1)
    L = lcm(*range(1, n + 1))
    H = L + sum(L // j for j in range(1, n + 1))
    A = [L] + [L // j for j in range(1, n + 1)]
    a = reduce_power(A, q, n)
    # Construct the first CRT input exclusively from the short sums.
    M, r = 1, [0] * d
    bands = defaultdict(list)
    for p in range(q + 1, n + 1):
        if not is_prime(p):
            continue
        k = n // p
        bands[k].append(p)
        coeff = [0] * n
        for j in range(1, k + 1):
            coeff[p * j] = (L // p) * pow(j, -1, p)
        local = reduce_power(coeff, q, n)
        inv = pow(M, -1, p)
        r = [x + M * ((y - x) * inv % p) for x, y in zip(r, local)]
        M *= p
    assert r == [x % M for x in a]
    t = 3
    threshold = 4 * d * d * (L + L // n)
    while M * q**t <= threshold:
        t += 1
    return L, H, a, M, t, bands


def q_digits(q, L, a, t):
    n, m = q * q, q**t
    # Evaluate the separated moments. k=0 has no contribution modulo Phi_n.
    b = [0] * n
    b[0] = L + L // n
    for j in range(1, q):
        b[q*j] = L // (q*j)
    centre = reduce_power(b, q, n)
    assert all(x == y for x, y in zip(a[::q], centre[::q]))
    assert all((x - y) % q**3 == 0 for x, y in zip(a, centre))
    for k in range(1, t - 2):
        moment = [pow(j, k, m) for j in range(q)]
        for i in range(1, q):
            factor = L * (-q)**k * pow(i, -k - 1, m) % m
            for j, value in enumerate(moment):
                b[i + q*j] += factor * value
    assert all((x - y) % m == 0 for x, y in zip(a, reduce_power(b, q, n)))


def model(q, L, a, M, t):
    # Here I=(c). These are not the paired ideals from the main criterion.
    n, d = q*q, q*(q - 1)
    phi = Poly.cyclotomic(n)
    u = 3
    while 2 * M * q**(u + 1) <= L:
        u += 1
    assert 2*M*q**u <= L and u < t
    c = Poly(a) - Poly([0, 0, M*q**u])
    assert (c - Poly(a)).coeffs()[::q] == [0]  # zero relative trace
    N = int(phi.resultant(c))
    assert N > 0 and gcd(N, M*q) == 1
    Q = flint.fmpq_poly
    g, inv, _ = Q(c).xgcd(Q(phi))
    assert g == 1
    for w in (Poly([1]), Poly([1, -1])):
        b = inv * Q(w) % Q(phi)
        h, den = b.numer(), b.denom()
        assert gcd(den, M*q) == 1 and any(x % q for x in w)
        mass = sum(abs(v) for v in h)
        assert mass**d * N <= (2*d*den)**d
        assert den <= (L + L//n)*mass and 2*(L + L//n)*mass < M*den
        assert (h*c - den*w) % phi == 0
        err = (den*w - h*Poly(a)) % phi
        assert err.content() % (M*q**u) == 0
        assert err.content() % (M*q**(u+1)) != 0
    print("relaxed ideal q", q, "last passing digit", u)


def direction_check(q):
    # With the top 2-adic denominator cleared, reduce the two directions
    # mod 2. Check distinctness by gcd in F_2[X], not complex rounding.
    n = q*q
    phi = sum(1 << (j*q) for j in range(q))
    for r in range(1, n):
        a, b = phi, (1 << r) + 1
        while b:
            if a.bit_length() < b.bit_length():
                a, b = b, a
            a ^= b << (a.bit_length() - b.bit_length())
            if not a:
                a, b = b, 0
        assert a == 1
    for k in range(1, q):
        top = 1 << (k.bit_length() - 1)
        den = lcm(*range(1, k + 1))
        assert [j for j in range(1, k + 1) if den // j % 2] == [top]
        assert gcd(top, n) == 1


def twist(f, n, exponent):
    values = [0] * n
    for i, t in enumerate(f):
        values[i * exponent % n] = t
    return Poly(values)


def partial_norm(q, n, u, length, a, b):
    """Product of the u-orbit of a+bT modulo T^2, using binary splitting."""
    def red(f):
        return Poly(reduce_power(f, q, n))

    def multiply(pair, other):
        x, y = pair
        z, t = other
        return red(x * z), red(x * t + y * z)

    def block(k):
        if k == 1:
            return a, b
        half = block(k // 2)
        v = pow(u, k // 2, n)
        pair = multiply(half, tuple(twist(f, n, v) for f in half))
        if k % 2:
            pair = multiply(pair, tuple(twist(f, n, v*v % n) for f in (a, b)))
        return pair

    return block(length)


def norm_test(q, a):
    n = q*q
    c, e = partial_norm(q, n, q + 1, q, Poly(a), Poly([1]))
    for f in (c, e):
        assert all(not t for i, t in enumerate(f) if i % q)
    u = next(j for j in range(2, q) if len({pow(j, k, q) for k in range(q - 1)}) == q - 1)
    r, v = partial_norm(q, q, u, q - 1, Poly(c.coeffs()[::q]), Poly(e.coeffs()[::q]))
    assert r.degree() == 0 and v.degree() <= 0
    N, D = int(r[0]), int(v[0])
    assert N > 0
    if q <= 11:
        # Independent resultant interpolation at 0,...,d, via first differences.
        d = n - q
        phi = Poly.cyclotomic(n)
        row = [int(phi.resultant(Poly(a) + j)) for j in range(d + 1)]
        assert N == row[0]
        scale = lcm(*range(1, d + 1))
        derivative = 0
        for k in range(1, d + 1):
            row = [y - x for x, y in zip(row, row[1:])]
            derivative += (-1)**(k-1) * (scale // k) * row[0]
        assert derivative == scale * D
    return N.bit_length(), gcd(N, D)


def balanced_product(q, bands):
    result = 1
    for ps in bands.values():
        by_class = [prod(p for p in ps if p % q == r) for r in range(q)]
        whole = prod(ps)
        result *= min(whole, (whole // max(by_class))**2)
    return result


def two_groups():
    q = 17
    n, d = q*q, q*(q-1)
    _, H, _, _, _, bands = data(q)
    balanced = balanced_product(q, bands)
    labels = [u for u in range(2, n-1) if u % q and u < pow(u, -1, n)]
    assert len(labels) == (d-2)//2
    directions = {u: 1 for u in labels}
    # Coarse rational bounds suffice here. exp(T) < (27183/10000)^T.
    T = 3*d*q
    high = 27183**T
    low = 10000**T
    p, groups = n**3 + 1, []
    for _ in range(2):
        m, count = 1, 0
        while m * low < high:
            while not is_prime(p):
                p += n
            u = min(directions, key=directions.get)
            z = next(t for j in range(2, p)
                     if (t := pow(j, (p-1)//n, p)) and pow(t, q, p) != 1)
            assert pow(z, n, p) == 1
            assert pow(z, u, p) not in (z, pow(z, -1, p))
            assert p.bit_length() < T
            directions[u] *= p
            m *= p
            count += 1
            p += n
        # log 2 < 7/10 and log n < 57/10, B=1.
        assert m.bit_length() * 7 < 20*T
        assert m.bit_length() * 7 * 57 < 100*n*n
        assert m*m < H**d
        groups.append((count, m))
    assert gcd(groups[0][1], groups[1][1]) == 1
    assert max(directions.values()) < balanced
    with localcontext() as ctx:
        ctx.prec = 18
        print("q=17, (primes, log m)", [(i, str(Decimal(m).ln())) for i, m in groups])
        print("max load", Decimal(max(directions.values())).ln(),
              "balanced", Decimal(balanced).ln())


if __name__ == "__main__":
    print("Python", python_version(), system(), machine(), "python-flint", flint.__version__)
    two_groups()
    for q in range(3, 48, 2):
        if not is_prime(q):
            continue
        L, H, a, M, t, bands = data(q)
        q_digits(q, L, a, t)
        direction_check(q)
        assert balanced_product(q, bands) <= M
        if 5 <= q <= 13:
            model(q, L, a, M, t)
        if q <= 23 or q == 47:
            bits, common = norm_test(q, a)
            print("q", q, "digits", t, "norm bits", bits, "gcd", common, flush=True)
        else:
            print("q", q, "digits", t, flush=True)
