"""Reproduce §6 of the prescribed odd contacts note (Python and SymPy)."""

from itertools import product
from math import gcd, isqrt, lcm, log, prod

from sympy import Poly, cyclotomic_poly, divisors, isprime, primerange, symbols


def power(n, p):
    # The floating estimate only initializes the exact integer comparisons.
    e = int((n.bit_length() - 1) * log(2) / log(p))
    x = p**e
    while x > n:
        x //= p
        e -= 1
    while x * p <= n:
        e += 1
        x *= p
    return e, x


def checks(low, high, bound):
    for p in primerange(5, bound + 1):
        _, x = power(low, p)
        assert high < p * x
        if 2 * x <= high and low < 3 * x:
            assert 2 * x <= low <= high < 3 * x
            yield p


def digit(n, p):
    e, x = power(n, p)
    assert e >= 2 and 2 * x <= n < 3 * x
    c = n * p // x - 2 * p
    # Directly use all surviving indices; p^(e-1) is not expanded into a sum.
    y = pow(-2, x // p, p * p)
    total = 0
    for i in range(1, 2 * p + c + 1):
        coeff = p * pow(i, -1, p * p) if i % p else pow(i // p, -1, p * p)
        total += coeff * pow(y, i, p * p)
    assert total % p == 0
    b = (pow(3, p, p * p) - 3) // p
    b += 4 * sum(pow(-2, i, p) * pow(i, -1, p) for i in range(1, c + 1))
    assert total // p % p == b % p
    return e, c, b % p


def small_resultant():
    # Full coefficient list at n=729, with all integer resultants reduced mod 19^2.
    n, p = 729, 19
    t = symbols("t")
    common = lcm(*range(1, n + 1))
    cs = [common] + [common // i for i in range(1, n + 1)]
    poly = Poly.from_list([c % (p * p) for c in reversed(cs)], t)
    residues = {}
    for d in divisors(n)[1:]:
        residues[d] = int(Poly(cyclotomic_poly(d, t), t).resultant(poly)) % (p * p)
    assert residues == {3: 170, 9: 342, 27: 117, 81: 193, 243: 212, 729: 307}
    assert prod(residues.values()) % p == 0 and prod(residues.values()) % (p * p)
    assert digit(n, p) == (2, 0, 16)
    print("n=729, p=19:", residues)


def patterns(k, bound, ps, extra=1):
    left = isqrt((8 << k) // 5) + 1
    small = [p for p in checks(left**2, left**2, bound) if p not in ps]
    base = lcm(2, *(p - 1 for p in small))
    assert extra == 1 or (isprime(extra) and gcd(extra, base) == 1)
    modulus = base * extra * prod(p * p * ((p - 1) // 2) for p in ps)
    right = left + modulus - 1
    assert 3 * (1 << (k-1)) < left**2 <= right**2 < 7 * (1 << (k-2))
    assert [p for p in checks(left**2, right**2, bound) if p not in ps] == small
    print("k, small tests, base bits, total bits:", k, len(small),
          base.bit_length(), modulus.bit_length())

    def component(u):
        a = modulus // u
        assert gcd(a, u) == 1
        return a * pow(a, -1, u)

    terms = []
    for p in ps:
        v = (p - 1) // 2
        assert isprime(p) and isprime(v) and p % 120 == 59
        assert pow(-2, v, p) == 1 and (-2) % p != 1
        triplet = digit(left**2, p)
        assert triplet == digit(right**2, p) and triplet[2]
        print("p, d, e, c, digit:", p, v, *triplet)
        terms.append((component(v), component(p * p)))
    start = component(base)
    roots = set()
    for word in product(range(4), repeat=len(ps)):
        # 0,1,2,3 mean square unit, nonsquare unit, simple, ramified.
        residue = start + sum((1, 2, 0, 0)[j] * a + (p if j == 3 else 1) * b
                              for j, (a, b), p in zip(word, terms, ps))
        m = left + (residue - left) % modulus
        roots.add(m)
        n = m * m
        # Checking this single residue certifies n = 1 mod r-1 at EVERY small test.
        assert m % base == 1 and m % 2 and m % extra == 0
        for j, p in zip(word, ps):
            v = (p - 1) // 2
            assert n % v == (1, 4, 0, 0)[j]
            assert m % (p * p) == (p if j == 3 else 1)
            assert pow(3 * (1 + pow(2, n % (p - 1), p)), v, p) == (1, p - 1, 0, 0)[j]
        if word == (2,) * len(ps):
            print("all simple m bits:", m.bit_length())
            if k == 641:
                print(m)
            for p in checks(n, n, bound + 50000):
                if pow(3 * (1 + pow(2, n % (p - 1), p)), (p-1)//2, p) == p-1:
                    assert p > bound
                    print("first detector:", p)
                    break
            else:
                raise AssertionError("detector not found within search interval")
    assert len(roots) == 4**len(ps)
    print("patterns:", len(roots))


if __name__ == "__main__":
    patterns(641, 1000, [5099, 12659, 19259, 30539, 50459, 87299])
    patterns(7329, 100000, [64019, 65579, 74099, 81899, 88379, 90659], extra=100003)
    small_resultant()
