from math import isqrt


def primes(N):
    return [n for n in range(2, N + 1)
            if all(n % k for k in range(2, isqrt(n) + 1))]


def order(p, d):
    x, r = p % d, 1
    while x != 1:
        x, r = x * p % d, r + 1
    return r


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def gcd_degree(a, b, p):
    a, b = trim(a[:]), trim(b[:])
    while b:
        inv = pow(b[-1], -1, p)
        while len(a) >= len(b):
            k, c = len(a) - len(b), a[-1] * inv % p
            for j, v in enumerate(b):
                a[k + j] = (a[k + j] - c * v) % p
            trim(a)
        a, b = b, a
    return len(a) - 1


def harmonic_coeffs(m, p):
    return [pow(j, -1, p) for j in range(1, m + 1)]


def cyclo(q, L):
    return [int(j % L == 0) for j in range((q - 1) * L + 1)]


def product(a, b, p):
    c = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            c[i + j] = (c[i + j] + u * v) % p
    return c


def main():
    ps = primes(397)
    prime_checks = power_checks = edge_checks = positive = 0
    square_checks = square_strict = 0
    for q in (q for q in primes(79) if q >= 7 and q % 4 == 3):
        L = 1
        while q * L <= 343:
            d, f = q * L, (q - 1) * L // 2
            phi = cyclo(q, L)
            for p in ps:
                if p == q or p < 5 or order(p, d) != f:
                    continue
                for m in range(f + 1, min(d, p - 1) + 1):
                    g = gcd_degree(harmonic_coeffs(m, p), phi, p)
                    if L == 1:
                        prime_checks += 1
                        if m <= q - 3 or m == q:
                            assert g == 0, (q, L, p, m, g)
                        elif m == q - 2:
                            edge_checks += 1
                            if g:
                                assert (m * (m - 1) + 2) % p == 0
                        elif m == q - 1:
                            edge_checks += 1
                            if g:
                                assert (sum(pow(j, -2, p) for j in range(1, m + 1))
                                        - 1 + pow(m, -1, p)) % p == 0
                    else:
                        power_checks += 1
                        if m <= d - 3 * L - 4 or (m == d and (q - 3) * L >= 7):
                            assert g == 0, (q, L, p, m, g)
                    positive += bool(g)
            L *= q
        for p in ps:
            if p <= q or p > q*q or order(p, q) != (q - 1)//2:
                continue
            m = q*q//p
            g1 = gcd_degree(harmonic_coeffs(m, p), cyclo(q, 1), p)
            assert g1 == 0, (q, p, m, g1)
            square_checks += 1
            if pow(p, q - 1, q*q) != 1:
                g2 = gcd_degree(harmonic_coeffs(m, p), cyclo(q, q), p)
                assert g2 == 0, (q, p, m, g2)
                square_strict += int(m >= (q - 1)//2 + 1)
    # Independent convolution controls for the central formula and symmetry.
    coeff_checks = 0
    for p in primes(61):
        if p < 5:
            continue
        for m in range(2, min(p, 20)):
            h = harmonic_coeffs(m, p)
            P = product(h, h[::-1], p)
            H = [0]
            for c in h:
                H.append((H[-1] + c) % p)
            assert P == P[::-1]
            for t in range(1, m):
                assert (P[t-1]*(m-t)-H[t]-H[m-t]+H[m]) % p == 0
                coeff_checks += 1
            assert P[m-1] == sum(c*c for c in h) % p
    # Positive control for the inversion-orbit mechanism: choose h equal
    # to one degree-three factor of Phi_7 over F_11, rather than harmonic.
    # Find a monic cubic with a primitive-root zero, then test its product.
    phi = cyclo(7, 1)
    found = False
    for a in range(11):
        for b in range(11):
            h = [10, a, b, 1]
            if gcd_degree(h, phi, 11) == 3:
                assert gcd_degree(product(h, h[::-1], 11), phi, 11) == 6
                found = True
                break
        if found:
            break
    assert found
    print('prime, prime-power, boundary, nonzero gcd, square, strict, coefficients:',
          prime_checks, power_checks, edge_checks, positive, square_checks,
          square_strict, coeff_checks)


if __name__ == '__main__':
    main()
