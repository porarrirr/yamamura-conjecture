"""Optional bounded-g corollary of #899's linear-mask test, not existence."""
from math import gcd, isqrt, prod

from flint import nmod_poly as Poly


def prime(n):
    return n > 1 and all(n % j for j in range(2, isqrt(n)+1))


def large_prime():
    # Exact Lucas primality certificate for the only large forbidden divisor.
    r = 40911050578149780601
    factors = (2, 2, 2, 3, 5, 5, 11, 13, 37, 43, 139, 631, 3416953)
    assert prod(factors) == r-1 and all(map(prime, factors))
    for a in range(2, 512):
        if pow(a, r-1, r) == 1 and all(gcd(pow(a, (r-1)//l, r)-1, r) == 1
                                       for l in set(factors)):
            return r
    raise AssertionError("no Lucas certificate")


def remove(n, a):
    while (d := gcd(n, a)) > 1:
        n //= d
    return n


def main():
    forbidden = {
        (29, 6, 3): 13, (29, 9, 3): 13, (31, 11, 5): 11,
        (43, 7, 5): 3500201, (43, 19, 13): large_prime(),
        (47, 32, 11): 134707, (59, 37, 33): 23, (61, 59, 13): 187123,
        (67, 47, 25): 761, (67, 53, 7): 175897,
    }
    assert all(r == large_prime() or prime(r) for r in forbidden.values())
    primes = [p for p in range(3, 72, 2) if prime(p)]
    assert [p for p in primes if p % 8 == 1] == [17, 41]
    assert all(p % 3 == 2 for p in (17, 41))
    cells = factors = hits = 0
    for p in primes:
        X = Poly([0, 1], p)
        for b in range(1, p):
            cells += 1
            H = Poly([b*pow(j, -1, p) for j in range(1, b+1)], p)
            product = Poly([1], p)
            for f, mult in H.factor()[1]:
                factors += 1
                product *= f**mult
                d = f.degree()
                # Irreducibility from Frobenius, independent of factor oracle.
                assert f.leading_coefficient() == 1 and mult >= 1 and d >= 1
                if d == 1:
                    continue
                assert X.pow_mod(p**d, f) == X
                for l in range(2, d+1):
                    if d % l == 0 and prime(l):
                        assert (X.pow_mod(p**(d//l), f)-X).gcd(f).is_one()
                if d % 2 == 0 or f[0] != p-1:
                    continue
                A = remove(p**d-1, p-1)
                if not X.pow_mod(A, f).is_one():
                    continue
                hits += 1
                r = forbidden.pop((p, b, d))
                assert r % (p-1) != 1 and A % r == 0
                assert not X.pow_mod(remove(A, r), f).is_one()
                print("rejected", p, b, d, "by", r)
            assert product == H
    assert not forbidden
    print("primes, digits, distinct factors by cell, final rejects:",
          len(primes), cells, factors, hits)


if __name__ == "__main__":
    main()
