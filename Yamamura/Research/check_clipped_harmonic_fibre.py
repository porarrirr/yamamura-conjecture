"""Exact replay via direct row polynomials, separate Euler jets, and cyclotomic gcd."""
from math import prod
from flint import fmpz_poly, nmod_poly
from sympy import n_order, primerange


def polynomial_range(p, q, t, rows):
    return nmod_poly([
        pow(prod(t*j+i for i in rows) % p, -1, p) for j in range(q)
    ], p)


def jet_gcd(P, a):
    # gcd of the first a ordinary derivatives, including derivative zero.
    G = P.gcd(P)
    for _ in range(1, a):
        P = P.derivative()
        G = G.gcd(P)
    return G


def row_gcd(p, q, t, rows):
    G = nmod_poly([], p)
    for i in rows:
        G = G.gcd(nmod_poly([pow(t*j+i, -1, p) for j in range(q)], p))
    return G


def cyclo_gcd(p, b, d):
    H = nmod_poly([0] + [pow(i, -1, p) for i in range(1, b+1)], p)
    Phi = nmod_poly([int(c) for c in fmpz_poly.cyclotomic(d).coeffs()], p)
    return H.gcd(Phi)


def main():
    windows = strict_cuts = exact_cuts = 0
    for p in primerange(11, 182):
        orders = {m: int(n_order(p, m)) for m in range(3, 76, 2) if m % p}
        conductors = {}
        for t in range(3, 14, 2):
            conductors[t] = [(m, f) for m, f in orders.items()
                             if t % p and n_order(p, t*m) == t*f]
        for b in range(1, p):
            for t, ms in conductors.items():
                q, r = divmod(b, t)
                if q < 1:
                    continue
                S, L = range(r+1, t+1), range(1, r+1)
                assert jet_gcd(polynomial_range(p, q, t, S), len(S)) == row_gcd(p, q, t, S)
                if r:
                    assert jet_gcd(polynomial_range(p, q+1, t, L), len(L)) == row_gcd(p, q+1, t, L)
                windows += 1
                for m, f in ms:
                    if (t-r)*f > q-1 or r*f > q:
                        assert cyclo_gcd(p, b, t*m).is_one(), (p, b, t, m, f)
                        exact_cuts += 1
                        if q >= t and f <= q+1-t:
                            strict_cuts += 1
    # Actual anchors beyond the bare relative length/nullity cut.
    for s, p, e, t, m in [(165,31,2,3,33),(891,31,3,3,33),(21,29,1,3,3)]:
        n = s*s
        d = t*m
        b = n//p**e
        k = n.bit_length()-1
        q,r = divmod(b,t)
        f = int(n_order(p,m))
        assert n % d == 0 and p**e <= n < p**(e+1)
        assert 3*2**k <= 2*n and 4*n < 7*2**k and s % 2
        assert n_order(p,d) == t*f and f <= q+1-t
        assert (t-r)*f > q-1 or r*f > q
        assert cyclo_gcd(p,b,d).is_one()
        print('anchor', n,p,e,b,t,q,r,m,f,d)
    print('row/jet shapes, cyclotomic exclusions, beyond nullity:',windows,exact_cuts,strict_cuts)


if __name__ == '__main__':
    main()
