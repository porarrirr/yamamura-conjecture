"""Exact checks for the mixed-cofactor 2-adic frequency cutoff (FLINT 0.9)."""
from math import gcd
from flint import nmod_poly
from sympy import Poly, Symbol, cyclotomic_poly

X = Symbol("X")


def scale(n):
    return 1 << (n.bit_length() - 1)


def word(n, h):
    """Terms (k-M, M/k) mod 2^h, grouped by the exact denominator shell."""
    M = scale(n)
    mod = 1 << h
    assert M >= mod
    return [(u * (M >> s) - M, ((1 << s) * pow(u, -1, mod)) % mod)
            for s in range(h)
            for u in range(1, n // (M >> s) + 1, 2)]


def original(n, h):
    M, mod = scale(n), 1 << h
    out = []
    for k in range(1, n + 1):
        v = (k & -k).bit_length() - 1
        s = M.bit_length() - 1 - v
        if s < h:
            out.append((k - M, ((1 << s) * pow(k >> v, -1, mod)) % mod))
    return sorted(out)


def phi_mod(d, mod):
    z = Poly(cyclotomic_poly(d, X), X)
    return nmod_poly([int(c) % mod for c in reversed(z.all_coeffs())], mod)


def product_tree(factors, f):
    while len(factors) > 1:
        factors = [(factors[i] * factors[i + 1]) % f
                   if i + 1 < len(factors) else factors[i]
                   for i in range(0, len(factors), 2)]
    return factors[0]


def layer(n, q, j, m, h):
    qj, mod = q**j, 1 << h
    d = qj*m
    f = phi_mod(d, mod)
    terms = word(n, h)
    if n <= 30000:
        assert sorted(terms) == original(n, h)

    def side(sign):
        factors = []
        for a in range(1, qj):
            if pow(a, (q - 1)//2, q) != sign:
                continue
            for b in range(m):
                u = (m*a + qj*b) % d
                cs = [0]*d
                for k, c in terms:
                    i = u*k % d
                    cs[i] = (cs[i] + c) % mod
                factors.append(nmod_poly(cs, mod) % f)
        return product_tree(factors, f)

    return side(1) - side(q-1)


def predicted(n, m):
    r = (m-1).bit_length()
    M, R = scale(n), 1 << r
    return r, (1 + (m*M <= R*(n-M)) + (4*m < 3*R)
               + (2*m*M <= R*(n-M//2))) % 2


def absolute_term_check():
    # No characteristic-zero or polynomial assumptions in this independent
    # integer enumeration of all relevant Laurent monomials. Repetitions
    # overestimate possible monomials, which is sufficient for the cut.
    count = 0
    for r in range(1, 11):
        R = 1 << r
        for upper in (6*R//4, 7*R//4-1):
            M, n = R*4, upper*4
            terms = word(n, r+1)
            table = [set() for _ in range(r+1)]
            table[0].add(0)
            for b in range(1, r+1):
                for k, c in terms[1:]:
                    s = (c & -c).bit_length()-1
                    if s <= b:
                        table[b].update(k//4+e for e in table[b-s])
            for b, freqs in enumerate(table):
                for e in freqs - {0}:
                    odd = abs(e)//(abs(e)&-abs(e))
                    assert odd < (1 << b), (r, upper, b, e)
                    count += 1
    return count


def main():
    # All four possible leading-shell presence patterns.
    cases = [(3, 7, 1, 2), (3, 13, 2, 2), (3, 19, 1, 1),
             (7, 3, 1, 2), (7, 3, 4, 3), (3, 11, 4, 2),
             (19, 3, 1, 2), (7, 17, 1, 1), (7, 23, 1, 1),
             (3, 25, 2, 1), (7, 15, 3, 1), (3, 17, 3, 1)]
    for q,t,a,layers in cases:
        m,n=t*t,t*t*q**(2*a)
        assert gcd(m,q)==1 and 6*scale(n) <= 4*n < 7*scale(n)
        r, predicted_bit = predicted(n,m)
        for j in range(1,layers+1):
            diff = layer(n,q,j,m,r+1)
            want = (1 << r) if predicted_bit and j==1 else 0
            assert diff == nmod_poly([want], 1 << (r+1)), (n,q,j,diff)
        print(n, q, m, r, predicted_bit, layers, flush=True)
    print("odd-frequency bounds checked:", absolute_term_check())
    print("mixed dyadic frequencies: PASS")


if __name__ == "__main__":
    main()
