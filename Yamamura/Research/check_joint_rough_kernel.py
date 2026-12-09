"""Exact independent harmonic-resultant and joint signature-budget controls."""
from math import gcd, isqrt, lcm, prod
import sympy as sp

X = sp.Symbol("X")


def bareiss(matrix):
    a = [row[:] for row in matrix]
    n = len(a)
    prev, sign = 1, 1
    for j in range(n - 1):
        if not a[j][j]:
            i = next((i for i in range(j + 1, n) if a[i][j]), None)
            if i is None:
                return 0
            a[j], a[i] = a[i], a[j]
            sign = -sign
        pivot = a[j][j]
        for i in range(j + 1, n):
            for k in range(j + 1, n):
                value = a[i][k] * pivot - a[i][j] * a[j][k]
                a[i][k], rem = divmod(value, prev)
                assert rem == 0
            a[i][j] = 0
        prev = pivot
    return sign * a[-1][-1]


def harmonic_norms(n):
    L = lcm(*range(1, n + 1))
    A = sp.Poly.from_list([L // j for j in range(n, 0, -1)] + [L], X)
    result = {}
    for d in sp.divisors(n)[1:]:
        phi = sp.Poly(sp.cyclotomic_poly(d, X), X)
        degree = phi.degree()
        # Independent multiplication matrix: reduce the *actual* polynomial.
        r = A.rem(phi)
        columns = []
        for _ in range(degree):
            columns.append([int(r.nth(i)) for i in range(degree)])
            r = (r * sp.Poly(X, X)).rem(phi)
        determinant = bareiss([list(row) for row in zip(*columns)])
        direct = int(sp.resultant(phi, A))
        assert direct == determinant > 0
        result[d] = direct
    return result


def signature(k, probes, residues):
    assert k % 2
    # The two independent mod-8 unit characters and all odd Legendre signs.
    bits = int(k % 4 == 3) | (int(k % 8 in (3, 5)) << 1)
    return bits | sum(1 << (i + 2) for i, p in enumerate(probes)
                      if k % p not in residues[p])


def run():
    n = 49
    R = harmonic_norms(n)
    assert [R[d].bit_length() for d in (7, 49)] == [427, 2998]
    small = list(sp.primerange(2, n + 1))
    M = prod(small)
    assert all(gcd(v, M) == 1 for v in R.values())
    assert gcd(R[7], R[49]) == 1
    probes = small[1:]
    residues = {p: {a*a % p for a in range(1, p)} for p in probes}
    def sig(k):
        return signature(k, probes, residues)
    s1, s2 = sig(R[7]), sig(R[49])
    assert {p for i, p in enumerate(probes) if (s1 >> (i+2)) & 1} == {11, 23}
    assert {p for i, p in enumerate(probes) if (s2 >> (i+2)) & 1} == {11, 19}
    assert (s1 | s2) & 3 == 0
    targets = [s1, s2, s1 ^ s2]
    first = [None] * 3
    # All targets are 1 mod 8, so no other residues can match.
    for k in range(1, 2_200_001, 8):
        if gcd(k, M) != 1:
            continue
        h = sig(k)
        for i, g in enumerate(targets):
            if h == g and first[i] is None:
                first[i] = k
        if all(first):
            break
    assert first == [1539841, 2189041, 1515721]
    independent_bound = isqrt(prod(first)) + 1
    assert independent_bound == 2260343908
    T = 10**11
    # K1=a*c, K2=b*c, K3=a*b, P=a*b*c, so each class is capped.
    caps = [T // first[1], T // first[0], T // first[2]]
    tables = [{} for _ in caps]
    for k in range(1, max(caps)+1, 2):
        if gcd(k, M) != 1:
            continue
        h = sig(k)
        for i, cap in enumerate(caps):
            if k <= cap:
                tables[i].setdefault(h, k)
    best = T + 1
    triple = None
    for h, c in tables[2].items():
        a, b = tables[0].get(s1 ^ h), tables[1].get(s2 ^ h)
        if a is not None and b is not None and a*b*c < best:
            best, triple = a*b*c, (a,b,c)
    assert caps == [45682, 64941, 65975]
    assert [len(t) for t in tables] == [6141, 8620, 8758]
    assert best == 71808025559 and triple == (12191, 191, 30839)
    assert all(gcd(triple[i], triple[j]) == 1 for i in range(3) for j in range(i))
    assert all(all(v == 1 for v in sp.factorint(a).values()) for a in triple)
    a,b,c = triple
    assert sig(a*c) == s1 and sig(b*c) == s2
    assert sig(a*b) == s1 ^ s2
    # These are relaxed candidate class products, NOT factors of the actual norms.
    # Separate strict coprimality control, with only probes through 17:
    small_probes = [p for p in probes if p <= 17]
    s17 = signature(R[7], small_probes, residues)
    assert s17 == signature(R[49], small_probes, residues) != 0
    assert signature(R[7]*R[49], small_probes, residues) == 0
    two = []
    for k in range(1, 12000, 8):
        if gcd(k, M) == 1 and signature(k, small_probes, residues) == s17:
            two.append(k)
            if len(two) == 2:
                break
    assert two == [7081, 11041] and gcd(*two) == 1
    assert prod(two) == 78181321
    # Actual gcd=1 implies both nontrivial kernels disjoint. Their product is W.
    # Their two least possible distinct representatives give the stricter bound.
    print("PASS exact harmonic norms, full local signatures, independent minima", first)
    print("joint class caps", caps, "minimum union", best, "candidate", triple)
    print("partial-probe private odd-prime mass >=", prod(two), "vs", two[0]**2)


if __name__ == "__main__":
    run()
