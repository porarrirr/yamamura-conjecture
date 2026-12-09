"""Standalone exact controls, Python standard library only."""
from itertools import combinations
from math import gcd, isqrt, lcm, prod
from random import Random


def primes_up_to(n):
    return [p for p in range(2, n + 1) if all(p % k for k in range(2, isqrt(p) + 1))]


def rank(vectors):
    basis = {}
    for v in vectors:
        while v:
            i = v.bit_length() - 1
            if i not in basis:
                basis[i] = v
                break
            v ^= basis[i]
    return len(basis)


def character(x, probes):
    assert all(x % p for p in probes)
    return sum((pow(x % p, (p - 1) // 2, p) == p - 1) << i
               for i, p in enumerate(probes))


def strip(x, small):
    for p in small:
        while x % p == 0:
            x //= p
    return x


def greedy(candidates):
    chosen = []
    vals = []
    for cost, v in sorted(candidates):
        if rank(vals + [v]) > len(vals):
            chosen.append(cost)
            vals.append(v)
    return chosen


def determinant(M):
    A = [list(row) for row in M]
    n = len(A)
    sign, prev = 1, 1
    for k in range(n - 1):
        if not A[k][k]:
            i = next((i for i in range(k + 1, n) if A[i][k]), None)
            if i is None:
                return 0
            A[k], A[i] = A[i], A[k]
            sign = -sign
        pivot = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = A[i][j] * pivot - A[i][k] * A[k][j]
                A[i][j], rem = divmod(num, prev)
                assert rem == 0
            A[i][k] = 0
        prev = pivot
    return sign * A[-1][-1]


def norm_prime_power(n, q, a):
    # Exact multiplication-by-L F_n matrix in Z[X]/Phi_(q^a).
    h = q ** (a - 1)
    D = h * (q - 1)
    lower = [j * h for j in range(q - 1)]
    L = lcm(*range(1, n + 1))
    v = [0] * D
    v[0] = 1

    def times_x(z):
        out = [0] + z[:-1]
        for j in lower:
            out[j] -= z[-1]
        return out

    b = [L] + [0] * (D - 1)
    for k in range(1, n + 1):
        v = times_x(v)
        for i in range(D):
            b[i] += (L // k) * v[i]
    cols = []
    for _ in range(D):
        cols.append(b)
        b = times_x(b)
    return determinant(list(zip(*cols)))


def main():
    R = [norm_prime_power(49, 7, a) for a in (1, 2)]
    assert [x.bit_length() for x in R] == [427, 2998]
    assert all(x > 0 for x in R) and gcd(*R) == 1
    for B in (17, 49, 245):
        small = primes_up_to(B)
        U = [strip(x, small) for x in R]
        assert U == R and [x % 11 for x in R] == [2, 8]
        # At 11 both factors have negative normalized residual sign.
        assert [character(x, [11]) for x in U] == [1, 1]
        assert gcd(*U) == 1
        assert rank([character(x, [11]) for x in U]) == 1
        print('actual n=49, B=', B, 'rank=1, collision budget=1, at least TWO private odd primes > B')
    rng = Random(396397)
    probes = [3, 5, 7, 11]
    P = [p for p in primes_up_to(100) if p > 11]
    candidates = [(p, character(p, probes)) for p in P]
    first = greedy(candidates)
    for _ in range(500):
        t = rng.randrange(2, 7)
        E = [[rng.randrange(4) if rng.random() < 0.35 else 0
              for _ in range(t)] for p in P]
        U = [prod(p ** e[j] for p, e in zip(P, E)) for j in range(t)]
        C = prod(gcd(U[i], U[j]) for i, j in combinations(range(t), 2))
        W = [character(p, probes) for p in P if C % p == 0]
        c = rank(W)
        columns = [character(x, probes) for x in U]
        r = rank(columns)
        outside = sum(rank(W + [v]) > c for v in columns)
        private = sum(sum(e) % 2 == 1 and sum(x > 0 for x in e) == 1 for e in E)
        odd = sum(sum(e) % 2 == 1 for e in E)
        assert private >= outside >= max(0, r - c) and odd >= private
        assert prod(first[:c]) <= C
        for k in range(1, min(4, len(first)) + 1):
            if C < prod(first[:k]):
                assert private >= max(0, r - k + 1)
    # Independent exhaustive greedy minimum test for a finite prime pool.
    for k in range(1, len(first) + 1):
        best = min(prod(p for p, _ in S) for S in combinations(candidates, k)
                   if rank([v for _, v in S]) == k)
        assert prod(first[:k]) == best
    print('500 integer factor-profile controls and exhaustive greedy minima PASS')


if __name__ == '__main__':
    main()
