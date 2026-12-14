"""Independent integer checks for harmonic-global-distance.md (no project imports)."""
from argparse import ArgumentParser
from itertools import product
from math import gcd, isqrt, lcm
from platform import machine, python_version, system
from random import Random
from time import monotonic

import flint
from flint import fmpz, fmpz_mat as Mat, nmod_poly


def prime(p):
    return p > 1 and all(p % a for a in range(2, isqrt(p) + 1))


def iroot3(a):
    b = 1
    while (b + 1) ** 3 <= a:
        b += 1
    return b


def capacity(n):
    h = iroot3(4 * n)
    A, C, D, T = h * h // 4, h, 2 * (h * h // 4), 3 * h // 2 - 1
    assert A * C <= n and 0 < D <= n and T >= C - 1
    assert A * (C * (T + 1) - C * (C - 1) // 2) > A * D + D * (D - 1) // 2
    return max(isqrt(n), (A - 1 + n * T) // D)


def qpower(x, q):
    a, b = 0, x.bit_length() + 1
    while b - a > 1:
        m = (a + b) // 2
        if fmpz(q) ** m <= x:
            a = m
        else:
            b = m
    return a, fmpz(q) ** a


def multiplication(q, a):
    # Cyclic convolution followed by subtracting the last entry in each q-row.
    n, d = q * q, q * (q - 1)
    return Mat([[a[(i - j) % n] - a[(d + i % q - j) % n]
                 for j in range(d)] for i in range(d)])


def exact(A):
    d = A.nrows()
    unit = Mat([[int(i == 0)] for i in range(d)])
    v = A.solve(unit)
    R = A.det()
    e = fmpz(1)
    for y in v.entries():
        e = e.lcm(y.denom())
    w = Mat([[y.numer() * (e // y.denom())] for y in v.entries()])
    assert A * w == e * unit and R > 0 and R % e == 0
    assert gcd(*w.entries()) == 1
    return R, e, w.entries()


def congruence_basis(x, M, q):
    """One call to LLL for all digits. The verified inequalities do not use its quality."""
    r = len(x)
    k = next(i for i, z in enumerate(x) if z % q)
    inverse = fmpz(pow(int(x[k]), -1, int(M)))
    T = Mat(r, r)
    for i in range(r):
        T[i, i] = 1
        T[i, k] = M if i == k else -(inverse * x[i] % M)
    T = T.lll(delta=0.75)
    assert abs(T.det()) == M
    assert all(z % M == 0 for z in (T * Mat([[z] for z in x])).entries())
    return T


def certificate(tag, x, M, q, B):
    r = len(x)
    T = congruence_basis(x, M, q)
    W = max(sum(map(abs, row)) for row in T.tolist())
    assert W ** r >= M
    # log W < 31 q^4/(384 B), using 2.718 < exp(1).
    ok = W ** (384 * B) * fmpz(1000) ** (31 * q**4) < fmpz(2718) ** (31 * q**4)
    print(f"  {tag} r={r} W_bits={W.bit_length()} below_31_384={ok}")
    if q == 11:
        assert ok


def truncated_box(q, d, B, L, t, x):
    k = d - (31*d + 384*B - 1)//(384*B)
    s = t - 31*t//(768*B)
    N = fmpz(q)**s
    T = congruence_basis([a % N for a in x[:k]], N, q)
    V = T.inv()
    assert V*T == Mat([[int(i == j) for i in range(k)] for j in range(k)])
    bound = max(sum(abs(V[i, j]) for i in range(k)) for j in range(k))
    # If |h|_infty < U and h T^(-1) is integral, the latter vanishes.
    U = min(fmpz(L), (bound.denom()+bound.numer()-1)//bound.numer())
    assert (U-1)*bound < 1 and U**k <= N
    assert q**6*U >= L
    print(f"  box k={k} s={s} certified_side={U} L={L}")


def real_input(q, lll_max, primes):
    start = monotonic()
    n, d = q * q, q * (q - 1)
    L = lcm(*range(1, n + 1))
    a = [L + L // n] + [L // j for j in range(1, n)]
    A = multiplication(q, a)
    R, e, w = exact(A)
    C = R // e
    D = C * (d * w[0] - q * sum(w[q::q]))
    G = R.gcd(D)
    assert D > 0 and G % C == 0 and C**2 % G == 0
    c = n - 2 ** (n.bit_length() - 1)
    assert e % q and w[0] % q and all(y % 2 == (j == c) for j, y in enumerate(w))
    K = capacity(n)
    assert e ** K >= R and 2 * q * R >= fmpz(L)**d >= R
    H0 = 2 * d * L
    assert max(sum(map(abs, row)) for row in A.tolist()) <= H0
    t, M = qpower(fmpz(L) ** (d - 1), q)
    assert M < R and M * q > fmpz(L) ** (d - 1)
    X = fmpz(pow(int(e), -1, int(M)))
    x = [(X * y) % M for y in w]
    assert all((y - int(i == 0)) % M == 0
               for i, y in enumerate((A * Mat([[z] for z in x])).entries()))
    H = max(map(abs, w))
    assert H0 * H >= e and L * H <= 8 * e and H * C <= 8 * q * M
    # The e multiplier and the half-shifted e multiplier.
    j = e % M
    k = (e * ((M + 1) // 2)) % M
    assert j and k
    for i, y in enumerate(x):
        assert (j * y - w[i]) % M == 0
        assert (2 * k * y - w[i] - M * int(i == c)) % (2 * M) == 0

    phi = [int(i % q == 0) for i in range(d + 1)]
    hits = 0
    for p in primes:
        num = nmod_poly([v % p for v in a], p).gcd(nmod_poly(phi, p)).degree()
        assert num <= K
        if p <= n:
            power = p
            while power * p <= n:
                power *= p
            assert num <= n // power - 1 and (p != q or num == 0)
        assert (R % p == 0) == (num > 0)
        hits += num > 0
    print(f"q={q} K={K} t={t} R_bits={R.bit_length()} C={C} G={G} support_hits={hits}")
    if q <= lll_max:
        B = 2 ** (sum(prime(p) and (q - 1) % p == 0 for p in range(2, q)) - 1)
        I = ([0, c] + [i for i in range(1, d) if i != c])[:32 * B]
        certificate("coordinate", [x[i] for i in I], M, q, B)
        rng = Random(870000 + q)
        rows = Mat([[rng.randrange(2 * n**3 * L) for _ in range(d)] for _ in range(32 * B)])
        vals = (rows * Mat([[y] for y in w])).entries()
        assert any(y % q for y in vals)
        assert e <= n * max(map(abs, vals)) <= n * (16 * n**4) * e
        assert gcd(*vals) <= (16 * n**4)**2
        certificate("linear", [y * X % M for y in vals], M, q, B)
        if q <= 7:
            truncated_box(q, d, B, L, t, x)
    print(f"  elapsed={monotonic()-start:.2f}s")


def forced_line():
    # A different element of the relative subfield, not the harmonic input.
    for q in (3, 5, 7):
        n, d = q*q, q*(q-1)
        L = lcm(*range(1, n+1))
        a = [0] * n
        a[0], a[q] = L + 1, 2*q
        A = multiplication(q, a)
        R, e, w = exact(A)
        _, M = qpower(fmpz(L) ** (d-1), q)
        assert R == e**q and e % q
        H = max(map(abs, w))
        assert H * max(sum(map(abs, row)) for row in A.tolist()) < M
        assert all((i == 0) == (y % 2 == 1) for i, y in enumerate(w))
        print(f"subfield q={q} log2_floor(C)={(R // e).bit_length()-1} forced_H_bits={H.bit_length()}")


def geometric_model():
    # Artificial inputs with cyclic quotient and only two independent starting values.
    for q in (5, 7, 11, 13):
        n, d = q*q, q*(q-1)
        L = lcm(*range(1, n+1))
        c = n - 2 ** (n.bit_length() - 1)
        a = [0]*n
        a[-c], a[1-c] = L-1, -2
        R, e, w = exact(multiplication(q, a))
        assert R == e and R % q and w[0] % q
        assert 2*q*R >= fmpz(L)**d >= R and L*max(map(abs, w)) <= 8*e
        assert all((z % 2) == (i == c) for i, z in enumerate(w))
        for i in range(1, q):
            assert (L-1)*w[i] - 2*w[i-1] == (i == c)*e
        _, M = qpower(fmpz(L)**(d-1), q)
        # A small two-dimensional lattice gives a single explicit multiplier.
        inv = fmpz(pow(int(e), -1, int(M)))
        x = [inv*y % M for y in w]
        ratio = x[c]*fmpz(pow(int(x[0]), -1, int(M))) % M
        a0, a1 = Mat([[1, ratio], [0, M]]).lll().tolist()[0]
        assert 0 < abs(a0) and max(abs(a0), abs(a1))**2 <= 4*M
        j = a0*fmpz(pow(int(x[0]), -1, int(M))) * fmpz(L-1)**q % M
        I = ([0, c] + [i for i in range(1, q) if i != c])[:q]
        height = max(min(j*x[i] % M, -j*x[i] % M) for i in I)
        assert j and height**2 <= 4*M*fmpz(L-1)**(2*q)
        print(f"geometric q={q} r={q} C=1 floor_gain_bits={(M//height).bit_length()-1}")


def image_check():
    # Small 2 x 2 examples allow a complete enumeration of the coefficient box.
    cells = 0
    for s, t in product(range(1, 6), repeat=2):
        A = Mat([[s, -t], [t, s]])
        R, e, w = exact(A)
        H = 8*(s+t)
        vals = [i*w[0]+j*w[1] for i, j in product(range(H), repeat=2)]
        assert len({v % e for v in vals}) == e
        W = max(map(abs, vals))
        for m in (7, 9, 25, 121):
            if gcd(e, m) != 1:
                continue
            size = len({v % m for v in vals})
            assert size <= min(m, 2*W+1) and size*(1+2*W//m) >= e
            cells += 1
    print(f"image cells={cells}")


def exhaustive():
    # 2D determinant bound and the one-dimensional exception on small odd moduli.
    rank1 = rank2 = 0
    for M in (9, 25, 27, 49):
        for k in range(1, M):
            for E in range(1, 2*M + 1):
                for F in range(1, M//2 + 1):
                    pts = [(a, b) for a in range(-E, E+1)
                           if abs(b := (k*a + M//2) % M - M//2) <= F]
                    if len(pts) == 1:
                        continue
                    x, y = pts[0]
                    if any(x*b != y*a for a, b in pts):
                        assert len(pts) * M <= 36 * E * F
                        rank2 += 1
                    else:
                        g = gcd(*(a for a, b in pts))
                        if y:
                            assert max(abs(a) for a, b in pts) <= g * F
                        rank1 += 1
    print(f"rectangle rank1={rank1} rank2={rank2}")

    # Exhaust centred lifts for a small, nonscalar family (including nontrivial C).
    count = short = 0
    q, n, d = 3, 9, 6
    for u, v, shift in product(range(1, 12, 2), (6, 12), (1, 3)):
        if u % q == 0:
            continue
        a = [0]*n
        a[0], a[shift] = u, v
        A = multiplication(q, a)
        R, e, w = exact(A)
        bound = max(sum(map(abs, row)) for row in A.tolist())
        H = max(map(abs, w))
        for M in (27, 81, 243, 729, 2187):
            z = [int(y) * pow(int(e), -1, M) % M for y in w]
            lengths = []
            odd = []
            for j in range(1, M):
                y = [(j*b + M//2) % M - M//2 for b in z]
                h = max(map(abs, y))
                if h * bound < M:
                    k = (A * Mat([[b] for b in y]))[0, 0]
                    assert k and k % e == 0 and y == [k//e * b for b in w]
                    short += 1
                lengths.append(h)
                odd.append(max(abs((2*j*b - M*(i == 0) + M) % (2*M) - M)
                               for i, b in enumerate(z)))
            for length in (min(lengths), min(odd)):
                assert min(M, bound * H) <= length * bound <= H * bound
            assert R % e == 0
            count += 1
    assert rank1 and rank2 and short
    print(f"small matrices/moduli={count} short_multipliers={short}")


if __name__ == "__main__":
    arg = ArgumentParser()
    arg.add_argument("--max-q", type=int, default=13)
    arg.add_argument("--lll-max", type=int, default=11)
    args = arg.parse_args()
    print(system(), machine(), python_version(), flint.__version__, flint.__FLINT_VERSION__)
    primes = [p for p in range(2, 20001) if prime(p)]
    print(f"primes={len(primes)}")
    for q in range(3, args.max_q + 1, 2):
        if prime(q):
            real_input(q, args.lll_max, primes)
    forced_line()
    geometric_model()
    image_check()
    exhaustive()
