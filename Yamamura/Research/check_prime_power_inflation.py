#!/usr/bin/env python3
"""Exact controls for Frobenius inflation and square-degree witness towers."""
from math import isqrt, lcm


def is_prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def add(a, b, p):
    return trim([((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p
                 for i in range(max(len(a), len(b)))])


def rem(a, b, p):
    a = trim(a[:])
    while a and len(a) >= len(b):
        t = a[-1] * pow(b[-1], -1, p) % p
        k = len(a) - len(b)
        for i, x in enumerate(b):
            a[k + i] = (a[k + i] - t * x) % p
        trim(a)
    return a


def mul_mod(a, b, h, p):
    c = [0] * max(0, len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] = (c[i + j] + x * y) % p
    return rem(c, h, p)


def geom_mod(n, h, p):
    power, total = [1], []
    for bit in bin(n)[2:]:
        total = add(total, mul_mod(power, total, h, p), p)
        power = mul_mod(power, power, h, p)
        if bit == "1":
            total = add(total, power, p)
            power = rem([0] + power, h, p)
    return total


def resultant(a, b, p):
    """Euclidean resultant of explicitly provided polynomials over F_p."""
    ans = 1
    while True:
        da, db = len(a) - 1, len(b) - 1
        if db < 0:
            return 0
        if db == 0:
            return ans * pow(b[0], da, p) % p
        rr = rem(a, b, p)
        if not rr:
            return 0
        ans = ans * (-1)**(da * db) * pow(b[-1], da - len(rr) + 1, p) % p
        a, b = b, rr


def determinant(matrix, p):
    a = [row[:] for row in matrix]
    ans = 1
    for j in range(len(a)):
        k = next((i for i in range(j, len(a)) if a[i][j]), None)
        if k is None:
            return 0
        if k != j:
            a[k], a[j] = a[j], a[k]
            ans = -ans
        v = a[j][j]
        ans = ans * v % p
        for i in range(j+1, len(a)):
            w = a[i][j] * pow(v, -1, p) % p
            for k in range(j+1, len(a)):
                a[i][k] = (a[i][k] - w*a[j][k]) % p
    return ans % p


def multiplication_matrix(a, h, p):
    size = len(h) - 1
    cols = []
    a = rem(a, h, p)
    for _ in range(size):
        cols.append(a + [0] * (size - len(a)))
        a = rem([0] + a, h, p)
    return list(map(list, zip(*cols)))


def band_residue(m, n, p):
    h = [pow(j, -1, p) for j in range(1, m+1)]
    a = geom_mod(n, h, p)
    norm = determinant(multiplication_matrix(a, h, p), p)
    return (pow(h[-1], n - 1, p) * norm) % p


def quarter(n):
    e = n.bit_length() - 1
    return n // (1 << (e - 2))


def bareiss(a):
    a = [row[:] for row in a]
    n, sign, prev = len(a), 1, 1
    for k in range(n - 1):
        j = next((i for i in range(k, n) if a[i][k]), None)
        if j is None:
            return 0
        if j != k:
            a[k], a[j] = a[j], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k+1, n):
            for j in range(k+1, n):
                num = a[i][j] * pivot - a[i][k] * a[k][j]
                a[i][j], r = divmod(num, prev)
                assert r == 0
            a[i][k] = 0
        prev = pivot
    return sign*a[-1][-1] if n else 1


def seed_norm_mod8(n):
    ell = lcm(*range(1, n+1))
    h = [ell // j % 8 for j in range(1, n+1)]
    q = [1] * n
    return bareiss(multiplication_matrix(h, q, 8)) % 8


def pure_root_coeffs(n, p, e, r, modulus):
    """Coefficients of p**(e+r) F_(n*q) in (Z/modulus)[X]/(X**q-1)."""
    q = p**r
    out = [0] * q
    out[0] = p**(e+r) % modulus
    for i in range(1, n*q + 1):
        j, v = i, 0
        while j % p == 0:
            j //= p
            v += 1
        c = p**(e+r-v)
        if c % modulus:
            out[i % q] += c*pow(j, -1, modulus)
    return [x % modulus for x in out]


def check_singular_tower():
    n, p, e = 4489, 11, 3
    mod = p**(e+1)
    t = (pure_root_coeffs(n, p, e, 0, mod)[0] - p**e) % mod
    assert t % (p*p) == 5*p
    for r in (1, 2):
        a = pure_root_coeffs(n, p, e, r, mod)
        assert a == [t] + [0]*(p**r-1)
    k = next(k for k in range(1, 201) if quarter(n*p**(2*k)) == 6)
    assert (k, n*p**(2*k)) == (5, 116433099033889)
    for p in (3, 5, 7, 11):
        for e in (1, 2):
            for n in range(p**e, min(p**(e+1), p**e+3*p)):
                m, d = n//p**e, (n//p**(e-1)) % p
                t = (pure_root_coeffs(n, p, e, 0, p*p)[0] - p**e) % (p*p)
                assert t == (sum(pow(j,-1,p*p) for j in range(1,m+1)) +
                             p*sum(pow(j,-1,p) for j in range(1,d+1))) % (p*p)
    # w>e is a real obstruction: predicted valuation 4, actual 5.
    mod = 3**12
    a = pure_root_coeffs(7, 3, 1, 1, mod)
    v = bareiss(multiplication_matrix(a, [1,1,1], mod)) % mod
    assert v % (3**6) == 3**5
    print(f"singular tower: T/p ≡ 5 mod 11; exact pure-root reductions for r=1,2; hard k={k}")


def val(x, p):
    if not x:
        return float("inf")
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def pure_orbit_norm_data(a, p, h, precision):
    """Extract valuation and unit of an actual order-p**h orbit determinant."""
    mod = p**precision
    ph, lo = p**h, p**(h-1)
    cyclo = [int(i % lo == 0) for i in range(ph-lo+1)]
    red = rem(a, cyclo, mod)
    u = min(val(x, p) for x in red)
    assert u < precision
    mod1 = p**(precision-u)
    norm = bareiss(multiplication_matrix([x//p**u for x in red], cyclo, mod1)) % mod1
    assert norm != 0, "insufficient precision in the orbit determinant"
    v = val(norm, p)
    return (ph-lo)*u + v, norm//p**v % p


def check_all_depth():
    cases = ((7,3,1,1), (7,3,1,2), (7,3,1,3),
             (4489,11,3,1), (4489,11,3,2),
             (10591,11,3,1), (10591,11,3,2),
             (10583,11,3,2))
    for n,p,e,r in cases:
        precision = 24
        mod = p**precision
        a = pure_root_coeffs(n,p,e,r,mod)
        t = (pure_root_coeffs(n,p,e,0,mod)[0] - p**e) % mod
        scalar = (t + p**(e+r)) % mod
        predicted = []
        switches = 0
        for d in range(r):
            h = r-d
            exp = e+2*d+1
            phi = p**h-p**(h-1)
            use_fractional = val(scalar,p) > exp
            switches += use_fractional
            expected = exp*phi+p**(h-1) if use_fractional else val(scalar,p)*phi
            actual = pure_orbit_norm_data(a,p,h,precision)
            assert actual == (expected, 1), (n,p,e,r,d,expected,actual)
            predicted.append(expected)
            if d+1 < r:
                ell = d+1
                add = sum(pow(j,-1,mod) for j in range(1,n*p**ell+1) if j%p)
                scalar = (scalar + p**(e+ell)*add) % mod
        w = val(sum(a) % mod, p)
        from_one_scalar = min(r, max(0, (w-e)//2)) if w != float("inf") else r
        assert switches == from_one_scalar
        print(f"all-depth n={n}, p={p}, r={r}: orbit valuations {predicted}; J={switches}")


def main():
    tested, direct, singular, nonsingular = 0, 0, 0, 0
    for p in filter(is_prime, range(3, 44, 2)):
        for m in range(1, min(p, 10)):
            h = [pow(j, -1, p) for j in range(1, m+1)]
            h1 = sum(h) % p
            for e in (1, 2):
                pe = p**e
                for r in (0, 1, pe//2, pe-1):
                    n = m*pe + r
                    if n % 2 == 0:
                        continue
                    old = band_residue(m, n, p)
                    if n <= 2500:
                        assert resultant(h, [1]*n, p) == old
                        direct += 1
                    for j in (1, 2, 9):
                        q = p**j
                        new = band_residue(m, n*q, p)
                        assert new == (old if h1 else 0)
                        tested += 1
                        if h1:
                            nonsingular += 1
                        else:
                            singular += 1

    table = (3, 7, 1, 5)
    seeds = sorted(set(range(9, 34, 2)) | {a*a for a in (3, 5, 7, 9, 11)})
    for m in seeds:
        assert seed_norm_mod8(m) == table[quarter(m)-4]

    for s in (3, 5, 7, 9, 11):
        m = s*s
        for p in filter(is_prime, range(m+2, 12*m, 2)):
            h1 = sum(pow(j, -1, p) for j in range(1, m+1)) % p
            r = band_residue(m, m, p)
            if h1 and pow(r, (p-1)//2, p) == p-1:
                break
        else:
            raise AssertionError(f"no tower seed found for {m}")
        k = next(k for k in range(1, 201) if quarter(m*p**(2*k)) == 6)
        n = m*p**(2*k)
        assert band_residue(m, n, p) == r
        assert band_residue(m, m*p**(2*(k+37)), p) == r
        print(f"tower m={m}, p={p}, H_m(1)={h1}, residue={r}, first hard k={k}, n={n}")

    n, p, m = 4489, 11, 3
    assert 3*p**3 <= n < 4*p**3
    orig = band_residue(m, n, p)
    assert pow(orig, (p-1)//2, p) == p-1
    assert band_residue(m, n*p*p, p) == 0
    print(f"singularity control n={n}, p={p}, unit residue before={orig}, after=0")
    check_singular_tower()
    check_all_depth()
    assert (band_residue(9, 9, 163) * pow(9, 8, 163)) % 163 == 154 and pow(154,81,163) == 162
    assert next(k for k in range(1,201) if quarter(9*163**(2*k)) == 6) == 5
    print(f"PASS {tested} inflation cases ({nonsingular} stable, {singular} singular), "
          f"{direct} independent Euclidean checks, {len(seeds)} mod-8 seed controls, 5 towers")


if __name__ == "__main__":
    main()
