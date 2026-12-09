#!/usr/bin/env python3
"""Exact prime-field and mod-p^2 checks for fully split harmonic seeds."""
from math import isqrt, prod


CASES = {
    (9, 37): (2, (26, 581, 999), 25, 25, 1),
    (25, 401): (3, (331, 56872, 107869), 311, 311, 7),
    (25, 296251): (2, (225024, 67319709762, 94800320), 103335, 192916, 3),
    (49, 491): (2, (378, 93668, 144845), 77, 414, 7),
    (49, 63799): (6, (59383, 177356804, 3345874756), 21433, 42366, 11),
    (49, 7166839): (11, (606898, 36464827271025, 33327808064920),
                    5373957, 1792882, 2),
    (81, 2917): (5, (2434, 629589, 7429599), 1160, 1160, 12),
}


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def prime_divisors(n):
    ans = []
    for d in range(2, isqrt(n) + 1):
        if n % d == 0:
            ans.append(d)
        while n % d == 0:
            n //= d
    return ans + ([n] if n > 1 else [])


def hard_dyadic_quarter(n):
    power = 1 << (n.bit_length() - 1)
    return 6 * power <= 4 * n < 7 * power


def scalar_seed(m, p, g):
    assert prime(p) and p > m and (p - 1) % m == 0 and isqrt(m) ** 2 == m
    assert pow(g, p - 1, p) == 1
    assert all(pow(g, (p - 1) // ell, p) != 1 for ell in prime_divisors(p - 1))
    p2 = p * p
    harmonic = [pow(j, -1, p2) for j in range(1, m + 1)]
    roots = [pow(g, j * ((p - 1) // m), p) for j in range(m)]
    assert len(set(roots)) == m and roots[0] == 1
    rows = []
    for a in roots:
        assert pow(a, m, p) == 1
        w = (a - (pow(a, m, p2) - 1) * pow(m * pow(a, m - 1, p2), -1, p2)) % p2
        assert w % p == a and pow(w, m, p2) == 1
        h = sum(pow(w, j, p2) * coeff for j, coeff in enumerate(harmonic, 1)) % p2
        assert h != 0
        rows.append((a, w, h))
    assert rows[0][2] % p != 0
    singular = [row for row in rows if row[2] % p == 0]
    U = prod(h % p if h % p else h // p for (a, _, h) in rows if a != 1) % p
    return singular, U


def main():
    for (m, p), (g, special, even_expected, odd_expected, first_expected) in CASES.items():
        singular, U = scalar_seed(m, p, g)
        assert singular == [special], (m, p, singular)
        even_unit = m * U % p
        odd_unit = even_unit if p % 4 == 1 else -even_unit % p
        k = next(k for k in range(1, 100) if hard_dyadic_quarter(m * p ** (2 * k)))
        assert (even_unit, odd_unit, k) == (even_expected, odd_expected, first_expected)
        law = pow(odd_unit, (p - 1) // 2, p)
        assert law in (1, p - 1)
        print(f"m={m}, p={p}: singular={special}, U={U}, normalized units "
              f"even={even_unit}, odd={odd_unit}, odd unit nonsquare={law == p - 1}, first hard k={k}")
    assert next(r for r in range(3, 150, 2) if hard_dyadic_quarter(81 * 2917 ** r)) == 73
    print("PASS: seven split seeds, exact mod-p^2 and normalized-unit certificates")


if __name__ == "__main__":
    main()
