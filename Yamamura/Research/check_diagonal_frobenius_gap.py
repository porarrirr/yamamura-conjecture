import argparse
import math
import sympy as S

X = S.Symbol('X')


def dickson(r):
    d = [S.Poly(2, X), S.Poly(X, X)]
    for _ in range(2, r + 1):
        d.append(S.Poly(X, X) * d[-1] - d[-2])
    return d


def certificate(r):
    L = math.lcm(*range(1, r))
    c = [L] + [L//j + L//(r-j) for j in range(1,r)] + [L]
    D = dickson(r)
    s = r//2
    T = S.Poly(c[s], X) + sum((c[s+j]*D[j] for j in range(1,s+1)), S.Poly(0,X))
    P = S.Poly.from_list(c, X)
    # Independent reciprocal expansion, no substitutions with rational functions.
    assert P == S.Poly(sum(int(v)*X**(s-j)*(X**2+1)**j for (j,),v in T.terms()), X)
    C = 1
    for Q, _ in S.factor_list(T)[1]:
        assert Q.is_irreducible
        C *= abs(int(Q.resultant(Q.compose(D[r]))))
    assert C != 0
    assert C.bit_length() <= r**3 + r*r//2 - r + 1
    return P, C


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--max-gap', type=int, default=24)
    ap.add_argument('--max-prime', type=int, default=300)
    args = ap.parse_args()
    checks = collisions = excluded = 0
    for r in range(2, args.max_gap+1, 2):
        P, C = certificate(r)
        print('gap', r, 'certificate bits', C.bit_length())
        for p0 in S.primerange(r+3,args.max_prime+1):
            p = int(p0); n = p-r
            G = S.Poly.from_list([1]*n, X, modulus=p)
            F = S.Poly.from_list([pow(j,-1,p) for j in range(n,0,-1)]+[1],X,modulus=p)
            R = S.Poly.from_list(list(reversed(F.all_coeffs())),X,modulus=p)
            B = S.Poly(P.as_expr(),X,modulus=p)
            # Check reflection mod G, using original coefficients and independent rational formula.
            L = math.lcm(*range(1,r)); shift = S.Poly(X**r,X,modulus=p)
            assert ((F + shift*R)*L-B).rem(G).is_zero
            common = G.gcd(F).gcd(R)
            checks += 1
            if C % p:
                excluded += 1
                assert common.degree()==0
            if common.degree()>0:
                collisions += 1
                print("collision", n, p, r, common.as_expr())
                assert C % p == 0
    print('checks',checks,'excluded',excluded,'collisions',collisions)


if __name__ == '__main__':
    main()
