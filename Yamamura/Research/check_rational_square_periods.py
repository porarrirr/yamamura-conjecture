"""Exact checks for rational-square-periods.md. Python 3 standard library."""
from itertools import product
from math import gcd, isqrt, log, prod


def primes(limit):
    ok = bytearray([1]) * (limit + 1)
    for q in range(2, isqrt(limit) + 1):
        if ok[q]:
            ok[q*q::q] = bytes((limit - q*q) // q + 1)
    return [p for p in range(2, limit + 1) if ok[p]]


def symbol(x, p):
    y = pow(x, p // 2, p)
    assert y in (0, 1, p - 1)
    return -1 if y == p - 1 else y


def jacobi(x, n):
    """Independent check of each selected character, via reciprocity."""
    ans = 1
    while x := x % n:
        while x % 2 == 0:
            x //= 2
            if n % 8 in (3, 5):
                ans = -ans
        if x % 4 == n % 4 == 3:
            ans = -ans
        x, n = n, x
    return ans if n == 1 else 0


def q3(m):
    n = m*m
    return n >> (n.bit_length() - 3) == 6


def towers():
    for p, b, c, x, s, z, start in [(83, 3, 5, 2, -1, 77, 3), (47, 8, 13, 5, 1, 42, 5)]:
        d = p // 2
        assert pow(z, d, p) == 1 and s*pow(z, b*b, p) % p == 2
        unit = pow(z, (c+x)**2, p)
        assert symbol(3*(1+s*unit), p) == -1
        if s == -1:
            assert symbol(3*(1+unit), p) == 1
        hits = []
        for k in range(64):
            m, r = divmod(c*p**(2*k+1) + x, b)
            assert not r and m % 2 == 1
            if m >= 1284239 and q3(m):
                hits.append(k)
            for j in range(4):
                n = (m*p**j)**2
                power = p**(4*k+2+2*j)
                assert 2*power <= n < 3*power
                assert pow(2, n, p) == s*unit % p
                assert jacobi(3*(1+pow(2, n, p)), p) == -1
        assert hits[0] == start
        print("tower", p, "first strict Q3 above cutoff", start, "hits", len(hits))


def signed_seeds(ps):
    # Scan both denominator parities, including exponents above one.
    counts = [0, 0, 0]
    for a in range(1, 13):
        for b in range(2, 10):
            if gcd(a, b) != 1:
                continue
            s = 1 if b % 2 == 0 else -1
            negative = 0
            for p in ps:
                if p > 5000:
                    break
                d = p // 2
                if p < 7 or p % 8 != (7 if s == 1 else 3) or gcd(d, b) != 1:
                    continue
                z = pow(2*s, pow(b*b, -1, d), p)
                assert pow(z, d, p) == 1 and s*pow(z, b*b, p) % p == 2
                # Put an actual odd root in band 2, e=4.
                lo = isqrt(2*p**4) + 1
                m = lo + (a*pow(b, -1, d) - lo) % d
                if m % 2 == 0:
                    m += d
                assert 2*p**4 <= m*m < 3*p**4
                y = s*pow(z, a*a, p) % p
                assert y == pow(2, m*m, p)
                sign = symbol(3*(1+y), p)
                assert sign == jacobi(3*(1+pow(2, m*m, p)), p)
                negative += sign == -1
                counts[sign+1] += 1
            assert negative
    # The zero seed uses order dividing (p-1)/8 and requires a different class.
    zero = [p for p in ps if p <= 5000 and p % 48 == 41 and pow(2, p//8, p) == 1]
    assert 89 in zero
    for p in zero:
        assert symbol(6, p) == -1
    print("seed signs (-,0,+)", counts, "zero-seed primes", len(zero))


def simultaneous(ps):
    # Six fixed roots, all odd multiples of three. Each sign in the CRT
    # prescription can differ from the preceding one.
    ratios = [(1, 2), (1, 3), (1, 4), (2, 3), (1, 5), (1, 6)]
    qs = [q for q in ps if 11 <= q <= 9000]
    modulus = prod(qs)
    low = 319 << 40000
    high = low + 6*modulus
    roots = []
    for a, b in ratios:
        m, step = 3, 6
        for i, q in enumerate(qs):
            target = (1 if i % 2 == 0 else -1)*a*pow(b, -1, q)
            m += step*((target-m)*pow(step, -1, q) % q)
            step *= q
        m = low + (m-low) % step
        assert low <= m < high and m % 6 == 3 and q3(m)
        assert (b*b*m*m-a*a) % modulus == 0
        roots.append(m)
    assert len(set(roots)) == len(ratios)
    found = {}
    lower, upper = low**2, high**2
    for p in ps:
        if p % 8 != 7:
            continue
        d = p // 2
        if modulus % d:
            continue
        # Floating point is only a hint. Inclusion is verified with integers.
        approx = (log(lower)-log(2))/log(p)
        e = int(approx)
        if approx-e > 0.41/log(p):
            continue
        power = p**e
        if not (e > 0 and 2*power <= lower and upper < 3*power):
            continue
        row = []
        for (a, b), m in zip(ratios, roots):
            z = pow(2, pow(b*b, -1, d), p)
            assert pow(z, d, p) == 1 and pow(z, b*b, p) == 2
            assert (b*b*m*m-a*a) % d == 0
            row.append(symbol(3*(1+pow(z, a*a, p)), p))
        key = tuple(row)
        if 0 in key or key in found:
            continue
        direct = tuple(jacobi(3*(1+pow(2, m*m, p)), p) for m in roots)
        assert key == direct
        found[key] = (p, e)
        if len(found) == 2**len(ratios):
            break
    assert set(found) == set(product((-1, 1), repeat=len(roots)))
    for mask in range(1, 1 << len(roots)):
        assert any(prod(x for i, x in enumerate(row) if mask >> i & 1) == -1
                   for row in found)
    print("joint", len(qs), "period primes,", len(found), "sign patterns, max p",
          max(p for p, _ in found.values()))
    print("one negative", [found[tuple(-1 if i == j else 1 for i in range(6))]
                           for j in range(6)])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable all checks.")
    prime_list = primes(3_200_000)
    towers()
    signed_seeds(prime_list)
    simultaneous(prime_list)
