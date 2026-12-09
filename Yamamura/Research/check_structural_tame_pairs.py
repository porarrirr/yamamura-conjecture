"""Replay local odd-permutation certificates without discriminants."""
import sympy as S

X = S.symbols("X")


def poly(n, p):
    return S.Poly.from_list([pow(k, -1, p) for k in range(n, 0, -1)] + [1], X, modulus=p)


def value(n, z, m):
    v = 0
    for k in range(n, 0, -1):
        v = (v + pow(k, -1, m)) * z % m
    return (v + 1) % m


def hard(n):
    return S.integer_nthroot(n, 2)[1] and n % 2 == 1 and n // (1 << (n.bit_length() - 3)) == 6


def main():
    for n, p, z, a in [(25, 751, 80, 249), (441, 491, 176, 29), (841, 9281, 4267, 3061)]:
        assert hard(n) and p > n and S.isprime(p)
        f = poly(n, p)
        assert S.gcd(f, f.diff()) == S.Poly(X-z, X, modulus=p)
        assert value(n, z, p*p) == a*p and 0 < a < p
        print(n, p, "single ramified pair", z)
    n, p = 25, 31
    assert hard(n) and p > n and S.isprime(p)
    f = poly(n, p)
    assert S.gcd(f, f.diff()) == S.Poly((X-2)*(X-4), X, modulus=p)
    assert [value(n, z, p*p) for z in (2, 4)] == [310, 186]
    print(n, p, "two ramified pairs; even inertia")
    n, p = 49, 61
    assert hard(n) and p > n and S.isprime(p)
    f = poly(n, p)
    assert S.gcd(f, f.diff()).degree() == 0
    unit, factors = S.factor_list(f)
    product = S.Poly(unit, X, modulus=p)
    degrees = []
    for g, m in factors:
        assert m == 1 and g.is_irreducible
        product *= g
        degrees.append(g.degree())
    assert product == f and sorted(degrees) == [3, 3, 6, 37]
    assert sum(d % 2 == 0 for d in degrees) % 2 == 1
    print(n, p, "odd Frobenius", sorted(degrees))


if __name__ == "__main__":
    main()
