"""Exact period, norm-product and rational-gap checks for the actual K_3."""
from fractions import Fraction
from math import gcd, isqrt, lcm


def prime_table(n):
    spf = list(range(n + 1))
    for p in range(2, isqrt(n) + 1):
        if spf[p] == p:
            for m in range(p*p, n + 1, p):
                if spf[m] == m:
                    spf[m] = p
    return spf


def factors(n, spf):
    out = set()
    while n > 1:
        p = spf[n]
        out.add(p)
        n //= p
    return out


def mul(x, y, p):
    a, b = x
    c, d = y
    return (a*c-3*b*d) % p, (a*d+b*c + ((p-3)*pow(2, -1, p) % p)*b*d) % p


def exponent(x, n, p):
    y = (1, 0)
    while n:
        if n % 2:
            y = mul(x, y, p)
        x = mul(x, x, p)
        n //= 2
    return y


def order(x, n, primes, p):
    assert exponent(x, n, p) == (1, 0)
    for q in sorted(primes):
        while n % q == 0 and exponent(x, n//q, p) == (1, 0):
            n //= q
    return n


def geom(n, p):
    a, s = (0, 1), (1, 0)
    u, v = (1, 0), (0, 0)
    while n:
        if n & 1:
            w = mul(u, s, p)
            v = ((v[0]+w[0]) % p, (v[1]+w[1]) % p)
            u = mul(u, a, p)
        w = mul(a, s, p)
        s = ((s[0]+w[0]) % p, (s[1]+w[1]) % p)
        a = mul(a, a, p)
        n //= 2
    return v


def resultant_mod(n, p):
    a, b = geom(n, p)
    c, d = mul((0, 1), (a, b), p)
    return (a*d-b*c) * pow(3, 1-n, p) % p


def q3(n):
    v = 1 << (n.bit_length()-1)
    return 6*v <= 4*n < 7*v


def gamma_norm(m):
    # z=4 gamma has trace -5 and norm 16.
    u, v = 2, -5
    for _ in range(m):
        u, v = v, -5*v-16*u
    return 2*16**m - 4**m*u


def test_rational_groups():
    # Synthetic control for the packing argument, not harmonic witnesses.
    count = 0
    largest = 0
    for x in (17, 29, 50, 80, 128):
        jmax, limit = 8, 60
        groups = {}
        for p in range(x, 2*x+1):
            for s in range(isqrt(3*p*p-1)+1, 2*p):
                for j in range(-jmax, jmax+1):
                    c = Fraction(s*s+j, p*p-1)
                    if c.denominator <= limit:
                        groups.setdefault(c, set()).add(Fraction(s, p))
        for c, vals in groups.items():
            vals = sorted(vals)
            count += len(vals)
            largest = max(largest, len(vals))
            assert all(b-a >= Fraction(1, 4*x*x) for a, b in zip(vals, vals[1:]))
            assert all(abs(c-a*a) <= Fraction(jmax+6, x*x) for a in vals)
            assert len(vals) <= 8*(jmax+6)+1
    return count, largest


def edge_table():
    def mul_q(x, y):
        a, b = x
        c, d = y
        return a*c-3*b*d, a*d+b*c-Fraction(3, 2)*b*d

    def power_q(x, r):
        z = (1, 0)
        for _ in range(r):
            z = mul_q(z, x)
        return z

    a, b = (0, 1), (-Fraction(3, 2), -1)
    table = {}
    for j in (3, 11):
        u, v = power_q(a, j)
        for inert in (False, True):
            z, w = power_q(b if inert else a, 4)
            c, d = z-u, w-v
            norm = c*c - Fraction(3, 2)*c*d + 3*d*d
            table[(j, inert)] = norm / (3**j*Fraction(11, 2))
    assert table == {(3, False): 1, (3, True): Fraction(509, 704),
                     (11, False): Fraction(25453, 139968),
                     (11, True): Fraction(70406783, 394149888)}
    return table


def check_semiprime_shortlists():
    spf = prime_table(250_010)
    controls = prime_candidates = successes = 0
    for s in range(5, 501, 2):
        n = s*s
        if not q3(n):
            continue
        for j in (2, 3):
            m = n+2 if j == 2 else (n+3)//4
            ps = factors(m, spf)
            if j == 3:
                ps.discard(3)
            if len(ps) != 2:
                continue
            q, r = sorted(ps)
            if m not in ((q*r,) if j == 2 else (q*r, 3*q*r)):
                continue
            controls += 1
            lo, hi = n//4+1, n//3
            candidates = set()
            for sign in (1, -1):
                b = (sign + q*((-2*sign)*pow(q, -1, r) % r)) % (q*r)
                p = lo + (b-lo) % (q*r)
                if p <= hi:
                    candidates.add(p)
            assert len(candidates) <= 2
            expected = set()
            for p in range(lo, hi+1):
                if p % q == 1 and p % r == r-1 or p % q == q-1 and p % r == 1:
                    expected.add(p)
            assert candidates == expected
            for p in candidates:
                if spf[p] != p or pow(-39, (p-1)//2, p) != p-1:
                    continue
                prime_candidates += 1
                if exponent((0, 1), n+j, p) == (1, 0):
                    successes += pow(resultant_mod(n, p), (p-1)//2, p) == p-1
    return controls, prime_candidates, successes


def main():
    cutoff, jmax = 6000, 80
    spf = prime_table(cutoff+1)
    data = {}
    hits = {}
    norm_checks = 0
    for p in range(5, cutoff):
        if spf[p] != p or pow(-39, (p-1)//2, p) != p-1:
            continue
        h, k = factors(p-1, spf), factors(p+1, spf)
        t = order((0, 1), p*p-1, h | k, p)
        a = order((3, 0), p-1, h, p)
        b = order((-1 % p, -pow(2, -1, p) % p), p+1, k, p)
        assert lcm(a, b) == t//gcd(t, 2) and a*b <= 2*t
        data[p] = t, a, b
        if p % 4 == 1 and t % 8 != 0 and t % 9 != 0:
            assert any(q > 3 for q in factors(a, spf))
            assert any(q > 3 for q in factors(b, spf))
        for e in (1, 2):
            pe = p**e
            lo, hi = isqrt(3*pe-1)+1, isqrt(4*pe-1)
            for s in range(lo | 1, hi+1, 2):
                n = s*s
                if not q3(n):
                    continue
                j0 = -jmax + (-n+jmax) % t
                for j in range(j0, jmax+1, t):
                    if j > 0 and e == 1:
                        short = min(a, b)
                        assert short*short <= 2*(4*p+j)
                        assert all(j % q == 0 or q == 2 or pow(-j, (q-1)//2, q) == 1
                                   for q in factors(short, spf))
                        if a <= b:
                            assert (3**a-1) % p == 0
                        else:
                            assert gamma_norm(b) % (p*p) == 0
                        norm_checks += 1
                    r = resultant_mod(n, p)
                    if pow(r, (p-1)//2, p) == p-1:
                        hits[(e, s, p, j)] = r
    assert data[73][0] == 888 and exponent((0, 1), 444, 73) == (72, 0)
    for case in [(1, 5, 7, 23), (2, 941, 503, 47), (2, 7195, 3779, 20),
                 (2, 7307, 3851, 2)]:
        assert case in hits
        print(case, 'joint order', data[case[2]][0], 'normalized resultant', hits[case])
    assert 2*941**2 - 7*503**2 == -101
    assert 8*7195**2 - 29*3779**2 == -189
    for s, j in ((5, 3), (7, 3), (29, 3), (21, 2), (21, 3)):
        n = s*s
        assert q3(n)
        if j == 2:
            assert spf[n+2] == n+2
        else:
            m = (n+3)//4
            assert spf[m] == m or (m % 3 == 0 and spf[m//3] == m//3)
        for p in range(5, n//3+1):
            if spf[p] != p:
                continue
            pe = p
            while pe*p <= n:
                pe *= p
            if 3*pe <= n < 4*pe and exponent((0, 1), n+j, p) == (1, 0):
                assert pow(resultant_mod(n, p), (p-1)//2, p) != p-1
    print(f"{len(data)} inert order splits, {norm_checks} positive depth-1 norm checks, "
          f"{len(hits)} exact signed-offset Q3 hits")
    table = edge_table()
    for s, j in ((5, 3), (41, 3), (323, 3), (21, 11), (159, 11)):
        n, p = s*s, (s*s+j)//4
        assert q3(n) and prime_table(p)[p] == p and 3*p <= n < 4*p
        inert = pow(-39, (p-1)//2, p) == p-1
        c = table[j, inert]
        res = resultant_mod(n, p)
        assert res == c.numerator*pow(c.denominator, -1, p)*pow(3, 1-n, p) % p
        assert pow(res, (p-1)//2, p) == p-1
        assert exponent((0, 1), n+j, p) != (1, 0)
        print(f"edge: s={s}, r={j}, p={p}, inert={inert}, resultant={res}")
    print('synthetic exact rational-gap controls:', test_rational_groups())
    print('semiprime CRT controls, inert candidate primes, hits:', check_semiprime_shortlists())


if __name__ == "__main__":
    main()
