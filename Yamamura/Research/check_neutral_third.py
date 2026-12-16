"""Exact controls for the third-band half-period criterion. Python 3.12+."""
from math import isqrt, prod


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def signs(p):
    return all(pow(a, p // 2, p) == p - 1 for a in (-39, 12, 55))


def lucas(n, p):
    # Adjacent power sums for the roots of x^2+3x+12. No exponent reduction.
    a, b, norm = 2, -3, 1
    for bit in bin(n)[2:]:
        aa = (a * a - 2 * norm) % p
        ab = (a * b + 3 * norm) % p
        bb = (b * b - 24 * norm) % p
        if bit == '0':
            a, b, norm = aa, ab, norm * norm % p
        else:
            a, b, norm = ab, bb, 12 * norm * norm % p
    return a


def examine(n, p, i, u):
    assert n == p**i + (p*p-1)//2 * u
    assert 3 * (pow(2, n, p) + 1) % p == 9
    observed = 11 * (pow(6, n, p) + pow(2, n, p) - lucas(n, p))
    assert observed % p == (55 if u % 2 else 121) % p
    assert pow(observed, p // 2, p) == (p-1 if u % 2 else 1)


def q3(m):
    n = m*m
    return n >> (n.bit_length() - 3) == 6


def main():
    gates = [p for p in range(17, 5000) if prime(p) and signs(p)]
    for p in gates:
        for i in range(4):
            for u in range(10):
                examine(p**i + (p*p-1)//2 * u, p, i, u)
    print('prime gates, exponent tests:', len(gates), len(gates) * 40)

    for m, p, e in [(1679, 31, 4), (2281, 113, 3), (115327, 257, 4),
                    (2579401, 113, 6), (2643241, 113, 6)]:
        assert p in gates
        u = (m*m - 1) // ((p*p-1)//2)
        assert u % 2 == 1
        for a in range(4):
            n = (m*p**a)**2
            assert 3*p**(e+2*a) <= n < 4*p**(e+2*a)
            examine(n, p, 2*a, u*p**(2*a))
        if m >= 1284239:
            assert q3(m) and prime(m) == (m == 2643241)
            assert 2*59**7 <= m*m < 3*59**7
            assert pow(3*(pow(2, m*m, 59)+1), 29, 59) == 58
    print('tower checks: 20; both large seeds also detected at 59')

    # The four rows share factors. Their squarefree products give both
    # neighbours of p after the exact powers of 2 and 3 are removed.
    rows = [(30103, 13444, [29, 53, 71, 173]),
            (105943, 11982, [17, 19, 41, 17657]),
            (106663, 11975, [29, 67, 199, 613]),
            (275767, 11067, [19, 41, 59, 34471])]
    X = 319 << 100000
    primes = sorted({q for _, _, qs in rows for q in qs})
    assert all(prime(q) for q in primes)
    for p, e, qs in rows:
        assert prime(p) and signs(p) and p % 16 == 7 and p % 9 in [4, 7]
        assert len(set(qs)) == len(qs) and p*p - 1 == 48 * prod(qs)
        assert 3*p**e <= X*X and (101*X)**2 < 40000*p**e
    for r, missing in [(3, None), (3, 29), (1, None)]:
        # m == 3 mod 8 gives v2(m²-1)=3; 1 mod 8 turns the shift even.
        m, modulus = r, 8
        for i, q in enumerate([3] + primes):
            t = 0 if q == missing else (-1)**i
            m += (t-m) * pow(modulus, -1, q) % q * modulus
            modulus *= q
        m = X + (m-X) % modulus
        assert 100*m <= 101*X and q3(m) and m % 3
        tested = 0
        for p, e, qs in rows:
            if missing in qs:
                continue
            u = (m*m-1) // ((p*p-1)//2)
            assert u % 2 == int(r == 3)
            examine(m*m, p, 0, u)
            tested += 1
        assert tested == (2 if missing else 4)
        print('residue mod 8, omitted prime, tested rows:', r, missing, tested)


if __name__ == '__main__':
    main()
