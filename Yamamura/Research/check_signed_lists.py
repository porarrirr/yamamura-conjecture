"""Small list-recovery check for Section 5a. Python 3.12.16 and SymPy 1.14.0."""

from math import prod
from sympy import Matrix, Poly, Symbol, primerange

t = Symbol("t")


def recover(lists, bound, hits, degree):
    """Interpolate a polynomial for distinct prime moduli with short lists."""
    modulus = prod(lists)
    width = max(map(len, lists.values()))
    assert width <= degree
    coeffs = [0] * width
    for q, roots in lists.items():
        # Local monic polynomial with a zero at every listed residue.
        h = Poly(t**(width-len(roots)) * prod(t-u for u in roots), t)
        e = modulus // q
        e *= pow(e, -1, q)
        for i in range(width):
            coeffs[i] += int(h.nth(i))*e
    h = t**width + sum((c % modulus)*t**i for i, c in enumerate(coeffs))
    polynomials = [modulus * t**i for i in range(width)]
    # Use monic multiples reduced in their lower coefficients.
    # This keeps large off-diagonal entries out of the input to SymPy.
    for j in range(width, degree+1):
        rem = Poly(t**j, t).rem(Poly(h, t))
        polynomials.append(t**j - sum((int(rem.nth(i)) % modulus)*t**i
                                      for i in range(width)))
    basis = Matrix([[int(p.nth(i))*bound**i for i in range(degree+1)]
                    for p in map(lambda v: Poly(v, t), polynomials)])
    reduced = basis.lll()
    v = [int(c) for c in reduced.row(0)]
    # Check the actual integer certificate without trusting the reduction.
    assert any(v) and all(c % bound**i == 0 for i, c in enumerate(v))
    f = Poly(sum(c // bound**i * t**i for i, c in enumerate(v)), t)
    assert all(f.eval(u) % q == 0 for q, roots in lists.items() for u in roots)
    assert sum(map(abs, v)) < prod(sorted(lists)[:hits])
    return {int(u) for u in f.ground_roots() if u.is_Integer and 0 <= u <= bound}


def main():
    # The moduli share a factor. In each slice, three entries are corrupted.
    qs = list(primerange(101, 158))
    a, bound, hits, degree = 11, 40000, len(qs)-3, 4
    cols = {}
    for i, q in enumerate(qs):
        cols[q] = set()
        for x in range(a):
            offset = 37 if (i+x) % len(qs) < 3 else 0
            for j in (0, 1):
                n = x + a*(500 + 37*x + 911*j + offset)
                cols[q].add((x, n % q))
        assert len(cols[q]) == 2*a
    def qualifies(n):
        return sum((n % a, n % q) in col for q, col in cols.items()) >= hits
    candidates = set()
    for x in range(a):
        lists = {q: {y for u, y in col if x == u} for q, col in cols.items()}
        assert all(len(v) == 2 for v in lists.values())
        candidates.update(n for n in recover(lists, bound, hits, degree) if n % a == x)
    recovered = {n for n in candidates if qualifies(n)}
    direct = {n for n in range(bound+1) if qualifies(n)}
    assert recovered == direct and len(direct) == 22
    print("moduli", len(qs), "threshold", hits, "slices", a,
          "recovered", len(recovered), "exhaustive", len(direct))


if __name__ == "__main__":
    main()
