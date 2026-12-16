"""Exact tests for terminal residue recovery, using SymPy 1.14.0."""

from fractions import Fraction
from math import prod

from sympy import Matrix, Poly, ZZ, primerange, symbols
from sympy.ntheory.modular import crt

X = symbols("X")


def first_vector(rows):
    """Exact small-rank LLL, recomputing orthogonal rows after each swap."""
    def dot(u, v):
        return sum(a*b for a, b in zip(u, v))
    i = 1
    while i < len(rows):
        star, norm = [], []
        for u in rows[:i]:
            w = list(map(Fraction, u))
            for v, n in zip(star, norm):
                c = dot(u, v)/n
                w = [a-c*b for a, b in zip(w, v)]
            norm.append(dot(w, w))
            star.append(w)
        u = rows[i]
        for j in reversed(range(i)):
            c = round(dot(u, star[j])/norm[j])
            u = [a-c*b for a, b in zip(u, rows[j])]
        rows[i] = u
        residual = dot(u, u) - sum(dot(u, v)**2/n for v, n in zip(star[:-1], norm[:-1]))
        if 4*residual >= 3*norm[-1]:
            i += 1
        else:
            rows[i-1], rows[i] = rows[i], rows[i-1]
            i = max(i-1, 1)
    return rows[0]


def recover(primes, sets, radius):
    """Find integers 0 <= m <= radius meeting at least half of the sets."""
    D = max(1, max(map(len, sets)))
    k = 8 * D
    Q = prod(primes)
    local = [Poly(X**(D - len(A)) * prod(X - a for a in A), X, domain=ZZ)
             for A in sets]
    coeffs = [int(crt(primes, [int(g.nth(i)) for g in local])[0]) for i in range(D)]
    G = Poly(X**D + sum(a*X**i for i, a in enumerate(coeffs)), X, domain=ZZ)
    for p, A in zip(primes, sets):
        assert all(G.eval(a) % p == 0 for a in A)
    rows = [Poly(Q*X**i, X, domain=ZZ) for i in range(D)]
    rows += [Poly(G.as_expr()*X**i, X, domain=ZZ) for i in range(k-D)]
    basis = Matrix([[f.nth(i)*radius**i for i in range(k)] for f in rows])
    det = Q**D * radius**(k*(k-1)//2)
    assert basis.det() == det
    b = first_vector([list(map(int, row)) for row in basis.tolist()])
    assert all(b[i] % radius**i == 0 for i in range(k))
    F = Poly(sum((b[i] // radius**i)*X**i for i in range(k)), X, domain=ZZ)
    assert not F.is_zero
    for p, A in zip(primes, sets):
        assert all(F.eval(a) % p == 0 for a in A)
    # The exact l1 bound is sufficient, even without the asymptotic estimates.
    assert sum(map(abs, b))**2 < min(primes)**len(primes)
    possible = {int(root) for root in F.ground_roots() if root.is_Integer}
    return {m for m in possible if 0 <= m <= radius and
            2*sum(m % p in A for p, A in zip(primes, sets)) >= len(primes)}


def main():
    primes = list(primerange(101, 199))
    assert len(primes) == 20
    radius = 12345
    for t in (0, 1, 7, 10, None):
        sets = [{(5 if i < 10 else 23) % p} for i, p in enumerate(primes)]
        if t is None:
            sets = [{5, 11} if i < 10 else {23, 30} for i, _ in enumerate(primes)]
        else:
            for i in range(t):
                sets[i] = set()
        got = recover(primes, sets, radius)
        want = {m for m in range(radius+1) if
                2*sum(m % p in A for p, A in zip(primes, sets)) >= len(primes)}
        assert got == want
        print("two residues" if t is None else f"empty sets {t}", "roots", sorted(got))


if __name__ == "__main__":
    main()
