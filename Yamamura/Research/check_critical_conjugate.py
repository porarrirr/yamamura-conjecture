"""Exact checks for the two-layer descent, q = 7307. No full norm is formed."""
from math import isqrt

from flint import nmod_poly

Q = 7307
N = Q**2
M = (Q - 1) // 2
P = 102299
X = nmod_poly([0, 1], 2)
MOD = X**M + 1


def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p) + 1))


def bit(a, p):
    c = pow(a, (p - 1) // 2, p)
    assert c in (1, p - 1)
    return int(c != 1)


def invertible(row):
    g, u, _ = row.xgcd(MOD)
    assert g == 1 and u * row % MOD == 1


def unit_rows():
    # sin(g*a*pi/q) / sin(a*pi/q), with g odd and congruent to 2.
    g = Q + 2
    a, y = 1, 82597
    assert prime(P) and P == 14 * Q + 1 and pow(y, Q, P) == 1 and y != 1
    infinity, finite = [], []
    for _ in range(M):
        infinity.append((g * a // Q) % 2)
        finite.append(bit(1 + y, P))
        a = 2 * a % Q
        y = y * y % P
    for row in (infinity, finite):
        invertible(nmod_poly(row, 2))
    print("unit weights at infinity and at the collision", sum(infinity), sum(finite))


def probe(p, moving=False):
    assert prime(p) and (p - 1) % Q == 0 and 2 * p < N < 3 * p
    y = next(r for i in range(2, p) if (r := pow(i, (p - 1) // Q, p)) != 1)
    assert pow(y, Q, p) == 1
    rows = []
    # For k > 2 on the return progression, q^(k-2) is 0 mod q,
    # and 1 mod the cofactor. At k = 2 its residue is simply 1.
    cofactor = (p - 1) // Q
    lower = Q * pow(Q, -1, cofactor) if moving else 1
    for power in (lower, Q):
        v, z, a = [], y, pow(2, power, p)
        for _ in range(M):
            v.append(bit((a + z) * (a + pow(z, -1, p)), p))
            z = z * z % p
        rows.append(nmod_poly(v, 2))
    print("probe", p, "root", y, "row weights", *(sum(map(int, r)) for r in rows))
    return rows


def contact(p, b, d):
    """Primitive part of gcd(X^d-1, H_b), including nonsplit factors."""
    t = nmod_poly([0, 1], p)
    h = nmod_poly([pow(i, -1, p) for i in range(1, b + 1)], p)
    common = h.gcd(t.pow_mod(d, h) - 1)
    return common // common.gcd(t.pow_mod(d // Q, h) - 1)


def below_degree():
    counts = [0, 0]
    found = []
    for x in range(1, Q):
        if pow(x, M, Q) != 1:
            continue
        f = next(e for e in (1, 13, 281, M) if pow(x, e, Q) == 1)
        # The only lift whose order is unchanged modulo Q^2.
        lift = pow(x, Q, N)
        assert lift % Q == x and pow(lift, f, N) == 1
        for layer, candidates in enumerate((range(x, N // (f + 1) + 1, Q), (lift,))):
            for p in candidates:
                if p % 2 == 0 or p * (f + 1) > N or not prime(p):
                    continue
                power = p
                while power * p <= N:
                    power *= p
                b = N // power
                if b <= f:
                    continue
                counts[layer] += 1
                d = Q if layer == 0 else N
                h = contact(p, b, d)
                if h.degree():
                    found.append((p, d, tuple(map(int, h))))
    wanted = ((82597 * 64415) % P, (-82597 - 64415) % P, 1)
    assert found == [(P, Q, wanted)]
    print("primitive gcds by layer", counts, "nontrivial", found)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    assert prime(Q) and M == 13 * 281 and prime(13) and prime(281)
    assert all(pow(2, 2*M // r, Q) != 1 for r in (2, 13, 281))
    assert 6 * 2**25 < 4 * N < 7 * 2**25
    unit_rows()
    a, b = probe(17799853)
    c, d = probe(18194431)
    invertible(a * d + b * c)
    assert (int(a(1)), int(b(1)), int(c(1)), int(d(1))) == (0, 1, 1, 1)
    print("binary character rank", 2 * M)
    first = a, probe(17902151)[0], c
    a, b = probe(17799853, moving=True)
    c, d = probe(17902151, moving=True)
    invertible(a * d + b * c)
    assert (int(a(1)), int(b(1)), int(c(1)), int(d(1))) == (1, 1, 0, 1)
    e, f = probe(18194431, moving=True)
    # All layers except the last two have combined word first + penultimate.
    x, y, z = first
    x, y, z = x + a, y + c, z + e
    invertible(x * (c*f + d*e) + y * (a*f + b*e) + z * (a*d + b*c))
    print("moving three-block rank", 3 * M)
    assert bit(3 * (1 + pow(2, N, 17799853)), 17799853) == 1
    t = (1 + X**13) * (1 + X**281)
    assert MOD.degree() - MOD.gcd(t).degree() == 3360
    below_degree()
