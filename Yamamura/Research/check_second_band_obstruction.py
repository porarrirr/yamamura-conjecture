#!/usr/bin/env python3
"""Exact n=49 control for the second-band existence gap.

Uses only the Python standard library.  This checks an already known degree;
it is not a uniform proof and introduces no new nonsquare-degree coverage.
"""

from math import isqrt, lcm


def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def resultant_mod(f, g, p):
    """Euclidean resultant over F_p, using ascending coefficient lists."""
    f = trim([x % p for x in f])
    g = trim([x % p for x in g])
    result = 1
    while g:
        m, d = len(f) - 1, len(g) - 1
        if d == 0:
            return result * pow(g[0], m, p) % p
        r = f.copy()
        inv_lc = pow(g[-1], -1, p)
        while len(r) >= len(g):
            shift = len(r) - len(g)
            scalar = r[-1] * inv_lc % p
            for j, coeff in enumerate(g):
                r[shift + j] = (r[shift + j] - scalar * coeff) % p
            trim(r)
        if not r:
            return 0
        result = result * (-1 if m * d % 2 else 1)
        result = result * pow(g[-1], m - (len(r) - 1), p) % p
        f, g = g, r
    return 0


def determinant_mod(a, p):
    """Independent Gaussian determinant over F_p."""
    a = [[x % p for x in row] for row in a]
    det = 1
    for i in range(len(a)):
        pivot = next((j for j in range(i, len(a)) if a[j][i]), None)
        if pivot is None:
            return 0
        if pivot != i:
            a[i], a[pivot] = a[pivot], a[i]
            det = -det
        diagonal = a[i][i]
        det = det * diagonal % p
        inverse = pow(diagonal, -1, p)
        for j in range(i + 1, len(a)):
            scalar = a[j][i] * inverse % p
            for k in range(i, len(a)):
                a[j][k] = (a[j][k] - scalar * a[i][k]) % p
    return det % p


def sylvester_resultant_mod(f, g, p):
    """Independent Sylvester determinant, retaining full input degrees."""
    m, d = len(f) - 1, len(g) - 1
    a = []
    for shift in range(d):
        a.append([0] * shift + list(reversed(f)) + [0] * (d - 1 - shift))
    for shift in range(m):
        a.append([0] * shift + list(reversed(g)) + [0] * (m - 1 - shift))
    return determinant_mod(a, p)


def prime_by_trial_division(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def main():
    n = 49
    denominator = lcm(*range(1, n + 1))
    harmonic = [denominator] + [denominator // k for k in range(1, n + 1)]
    critical = [1] * n
    r = (2**n + 1) // 3
    factors = (43, 4363953127297)
    assert r == factors[0] * factors[1]
    assert all(prime_by_trial_division(p) for p in factors)
    assert all(2 * p > n for p in factors)
    assert r % 8 == 3
    print(f"n={n}, R_n={r}={factors[0]}*{factors[1]}")
    print("Both factors are prime, and neither lies in (n/3,n/2).")

    expected = {3: 1, 5: 1, 7: 1, 11: 5, 13: 1, 17: 1, 19: 3}
    for p, residue in expected.items():
        w = resultant_mod(critical, harmonic, p)
        assert w == residue
        character = pow(w, (p - 1) // 2, p)
        assert character == (p - 1 if p == 19 else 1)
        print(f"p={p}: integral critical product mod p={w}, character={-1 if character == p-1 else 1}")

    p = 19
    w = resultant_mod(critical, harmonic, p)
    assert w == sylvester_resultant_mod(critical, harmonic, p)
    local_scaling = pow(denominator // p, n - 1, p)
    normalized = pow(2, -(n - 1), p) * r % p
    assert w == local_scaling * normalized % p
    assert r % p == 14 and pow(r, (p - 1) // 2, p) == p - 1
    discriminant_unit = n * pow(local_scaling, -1, p) * w % p
    assert discriminant_unit == 14
    print("p=19: both independent resultants agree; v_p(disc)=-48, normalized unit=14 (nonsquare).")

    p = 43
    w = resultant_mod(critical, harmonic, p)
    assert w == sylvester_resultant_mod(critical, harmonic, p)
    assert r % p == 0 and w != 0 and pow(w, (p - 1) // 2, p) == 1
    print(f"p=43 divides R_n but not the actual integral critical product (residue {w}).")
    print("PASS: this reproduces a known case and the band-location gap only.")


if __name__ == "__main__":
    main()
