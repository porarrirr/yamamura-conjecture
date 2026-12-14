"""Integer checks for harmonic-norm-gcd-bound.md. No earlier checker is imported."""
from argparse import ArgumentParser
from itertools import product
from math import gcd, isqrt, lcm, prod
from platform import machine, python_version, system
from time import monotonic

import flint
from flint import fmpz, fmpz_mat, fmpz_poly as Poly


def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p) + 1))


def setup(q):
    n, d = q * q, q * (q - 1)
    L = lcm(*range(1, n + 1))
    A = Poly([L] + [L // j for j in range(1, n + 1)])
    phi = Poly.cyclotomic(n)
    B = 2 ** (sum(prime(p) and (q - 1) % p == 0 for p in range(2, q)) - 1)
    c = n - (1 << (n.bit_length() - 1))
    assert 0 < c < d
    assert all((v % 2) == (j == n - c) for j, v in enumerate(A))
    assert ((A * (Poly([0, 1]) ** c) % phi) - 1).content() % 2 == 0
    assert A.derivative() == L * Poly([1] * n)
    return n, d, L, A, phi, B, c


def floor_log(x, q):
    lo, hi = 0, x.bit_length() + 1
    while hi > lo + 1:
        mid = (lo + hi) // 2
        if fmpz(q) ** mid <= x:
            lo = mid
        else:
            hi = mid
    return lo


def inverse_at_q(q, power, A, phi):
    # Newton over Z[X], with monic reduction and coefficient reduction separately.
    a = A % phi
    assert (a - a[0]).content() % q == 0 and a[0] % q
    v = Poly([pow(int(a[0]), -1, q)])
    k = 1
    while k < power:
        k = min(2 * k, power)
        m = fmpz(q) ** k
        err = Poly([z % m for z in ((2 - a * v) % phi)])
        v = Poly([z % m for z in ((err * v) % phi)])
    assert ((a * v % phi) - 1).content() % (fmpz(q) ** power) == 0
    return v


def lattice_block(q, m, z):
    # This is a search for a small basis. Every output matrix is checked anew.
    r = len(z)
    pivot = next(i for i, a in enumerate(z) if a % q)
    unit = pow(int(z[pivot] % m), -1, m)
    P = fmpz_mat(r, r)
    for i in range(r):
        P[i, i] = 1
        P[i, pivot] = m if i == pivot else -(int(z[i] % m) * unit % m)
    C = P.lll(delta=0.90)
    assert abs(C.det()) == m
    rows = C.tolist()
    y = [sum(x * a for x, a in zip(row, z)) for row in rows]
    assert all(a % m == 0 for a in y)
    norm = max(sum(map(abs, row)) for row in rows)
    assert norm ** r >= m
    return [a // m for a in y], norm, C


def run_certificate(q):
    start = monotonic()
    n, d, L, A, phi, B, c = setup(q)
    r = min(32 * B, d)
    # The indices are determined before computing the local inverse.
    indices = ([0, c] + [i for i in range(1, d) if i != c])[:r]
    size = fmpz(L) ** (d - 1)
    t = floor_log(size, q)
    M = fmpz(q) ** t
    assert M <= size < M * q
    v = inverse_at_q(q, t, A, phi)
    z = [v[j] for j in indices]
    original = z.copy()
    # A product check modulo 2, even for q where exact norms are not computed.
    parity = fmpz_mat(r, 1)
    parity[1, 0] = 1
    W, blocks, good, bits, worst = fmpz(1), 0, 0, 0, 0
    left = t
    width = 12 * r
    while left:
        k = min(left, width)
        z, norm, C = lattice_block(q, q ** k, z)
        parity = C * parity
        parity = fmpz_mat([[a % 2] for a in parity.entries()])
        assert any(parity.entries())
        if q <= 7:
            if blocks == 0:
                cumulative = C
            else:
                cumulative = C * cumulative
        blocks += 1
        if k == width:
            good += norm <= q ** 15
            worst = max(worst, norm.bit_length())
        W *= norm
        bits += norm.bit_length()
        left -= k
    if q <= 7:
        assert abs(cumulative.det()) == M
        assert cumulative * fmpz_mat([[a] for a in original]) == fmpz_mat([[M * a] for a in z])
        assert all(sum(map(abs, row)) <= W for row in cumulative.tolist())
        assert any(row[1] % 2 for row in cumulative.tolist())
    bound = 8 * q * W
    # 2 log(bound) < n^2/(12 B) via e > 2718/1000.
    passes = bound ** (24 * B) * fmpz(1000) ** (n * n) < fmpz(2718) ** (n * n)
    print(f"q={q} B={B} r={r} t={t} full={t//width} good={good} tail={t%width}"
          f" maxbits={worst} sum_bits={bits} bound_bits={bound.bit_length()}"
          f" test={passes} time={monotonic() - start:.2f}s", flush=True)
    if q <= 19:
        assert good == t // width
        if q < 11:
            assert bound ** (24 * B) * fmpz(1000) ** (n * n) > fmpz(2719) ** (n * n)
        else:
            assert passes
    return int(bound) if q <= 11 else None


def independent_norms(q, bound):
    # F'(0) by integer forward differences, the full denominator by a rational inverse.
    n, d, L, A, phi, _, _ = setup(q)
    vals = [phi.resultant(A + k) for k in range(d + 1)]
    R = vals[0]
    D = fmpz(0)
    for k in range(1, d + 1):
        vals = [b - a for a, b in zip(vals, vals[1:])]
        D += (-1) ** (k - 1) * (L // k) * vals[0]
    assert D % L == 0
    D //= L
    Q = flint.fmpq_poly
    g, inv, _ = Q(A).xgcd(Q(phi))
    assert g == 1
    e, w = inv.denom(), inv.numer()
    assert (w * A) % phi == e
    tr = d * w[0] - q * sum(w[q*i] for i in range(1, q-1))
    assert D * e == tr * R
    U = prod(p for p in range(2, n + 1)
             if prime(p) and p != q and 2 * p ** floor_log(n, p) > n)
    assert gcd(R, q * U) == 1 and D % (q * U) == 0 and D % (q * q)
    assert L ** d < 2 * q * R and R < L ** d
    assert 0 < L * D < 4 * d * R
    G = gcd(R, D)
    assert G * q * U <= D
    assert R % e == 0 and R // e < bound
    assert G % (R // e) == 0 and ((R // e) ** 2) % G == 0
    print(f"exact q={q} bits(F)={R.bit_length()} gcd={G} F/e={R // e}")


def check_profiles():
    # Independent product and linear coefficient. Local unit factors may cancel.
    hist = [0, 0, 0, 0]
    for p in (19, 37):
        for depths in product(range(5), repeat=3):
            for units in product((1, -1, 1 + p, 2), repeat=3):
                x = [p ** a * u for a, u in zip(depths, units)] + [1, 3, 5]
                c0 = prod(x)
                c1 = sum(c0 // u for u in x)
                g = gcd(c0, c1)
                v = 0
                while g % p == 0:
                    g //= p
                    v += 1
                a, b, c = sorted(depths, reverse=True)
                assert b + c <= v <= 2 * (b + c)
                if a > b:
                    assert v == b + c
                    hist[0] += 1
                elif a:
                    hist[1 + (v > b + c) + (v == a + b + c)] += 1
    assert all(hist)
    print("local positive profiles (unique, tied min, middle, total)", hist)


def check_blocks():
    # Exhaust the nonzero multipliers for every projective vector (1,x,...) here.
    total = 0
    for q, k, r in [(3, 2, 3), (5, 2, 3), (3, 3, 3), (7, 2, 2)]:
        m = q ** k
        for tail in product(range(m), repeat=r - 1):
            z = (1,) + tail
            rho = min(max(min(x * u % m, -x * u % m) for x in z)
                      for u in range(1, m))
            _, norm, C = lattice_block(q, m, z)
            assert norm * rho >= m
            # An (r-1)-minor prime to q makes r-1 next coordinates free.
            adj = C.inv() * m
            assert all(a.denom() == 1 for a in adj.entries())
            assert any(a.numer() % q for a in adj.entries())
            total += 1
    print("exhaustive local block vectors", total)

    # Non-harmonic input with a very large common denominator but fixed ratio 2:1.
    q, r, count = 5, 4, 7
    m = q ** (12 * r)
    M = m ** count
    D = 2 * M + 1
    z = [2 * pow(D, -1, M) % M, pow(D, -1, M), 0, 0]
    W = 1
    for _ in range(count):
        z, norm, _ = lattice_block(q, m, z)
        assert norm > q ** 15
        W *= norm
    assert 2 * W >= M
    print("non-harmonic bad blocks", count)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--max-q", type=int, default=17)
    args = parser.parse_args()
    print(system(), machine(), python_version(), flint.__version__, flint.__FLINT_VERSION__)
    check_profiles()
    check_blocks()
    for q0 in range(3, args.max_q + 1, 2):
        if prime(q0):
            cap = run_certificate(q0)
            if q0 <= 11:
                independent_norms(q0, cap)
