"""Exact Q3 replay in the actual third-band quadratic; standard library only."""
from math import gcd, isqrt, lcm


def primes_to(n):
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[:2] = b"\0\0"
    for p in range(2, isqrt(n) + 1):
        if sieve[p]:
            sieve[p*p::p] = b"\0" * ((n - p*p) // p + 1)
    return [p for p in range(2, n + 1) if sieve[p]]


def trace_list(n):
    t = [2, -3]
    for i in range(2, n + 1):
        t.append(-3 * t[-1] - 12 * t[-2])
    return t


def mul(x, y, mod):
    a, b = x
    c, d = y
    return ((a*c - 3*b*d) % mod, (a*d + b*c - 3*pow(2, -1, mod)*b*d) % mod)


def power(x, n, mod):
    y = (1, 0)
    while n:
        if n & 1:
            y = mul(y, x, mod)
        x = mul(x, x, mod)
        n //= 2
    return y


def geom(n, mod):
    # Compose (X^k, 1+X+...+X^(k-1)) in the quadratic quotient.
    a, s = (0, 1), (1, 0)
    u, v = (1, 0), (0, 0)
    while n:
        if n & 1:
            w = mul(u, s, mod)
            v = ((v[0] + w[0]) % mod, (v[1] + w[1]) % mod)
            u = mul(u, a, mod)
        w = mul(a, s, mod)
        s = ((s[0] + w[0]) % mod, (s[1] + w[1]) % mod)
        a = mul(a, a, mod)
        n //= 2
    return v


def norm(z, p):
    a, b = z
    # Determinant of the multiplication map in basis 1,X.
    u, v = mul((0, 1), z, p)
    return (a*v - b*u) % p


def divisors(n):
    d = [x for x in range(1, isqrt(n) + 1) if n % x == 0]
    return sorted(set(d) | {n // x for x in d})


def exact_order(x, order, p):
    return power(x, order, p) == (1, 0) and all(
        power(x, k, p) != (1, 0) for k in divisors(order) if k != order
    )


def q3(n):
    y = 1 << (n.bit_length() - 1)
    return 6*y <= 4*n < 7*y


def scaled_resultant(n, p, e):
    assert 3*p**e <= n < 4*p**e
    return pow(3, -(n - 1), p) * norm(geom(n, p), p) % p


def main():
    t = trace_list(250)
    prime_panel = set(primes_to(43691))
    assert [((1 << d) + 1) // 3 for d in (13, 17)] == [2731, 43691]
    assert {2731, 43691} <= prime_panel
    assert pow(scaled_resultant(441, 11, 2), 5, 11) == 1
    for r in (1, 5, 13, 17, 25, 37, 41, 61):
        assert not any(3*k < r <= 4*k for k in range(3, r+1, 6))
    g = {m: gcd(t[m], 3**m+1) for m in range(1, 250, 2)}
    assert [g[m] for m in (1, 5, 13, 17)] == [1, 1, 1, 103]
    assert all(gcd(f, v) == g[gcd(k, j)] for k, f in g.items() for j, v in g.items())
    checks = 0
    for p in primes_to(200):
        if p <= 3:
            continue
        roots = [x for x in range(p) if (2*x*x+3*x+6) % p == 0]
        for m, gm in g.items():
            opposite = len(roots) == 2 and {pow(x, m, p) for x in roots} == {1, p-1}
            assert (gm % p == 0) == opposite
            for mod in (p, p*p):
                assert (gm % mod == 0) == (
                    pow(-3, m, mod) == 1 and power((1, pow(2, -1, mod)), m, mod) == (1, 0))
                checks += 1
    controls = [(1815, 103, 3, 1, 34), (223, 11, 4, 1, 5),
                (56911, 179, 4, 2, 801), (1360557, 877, 4, 3, 384564)]
    for s, p, e, j, order in controls:
        n = s*s
        assert q3(n) and (n+j) % order == 0 and exact_order((0, 1), order, p)
        result = scaled_resultant(n, p, e)
        assert pow(result, (p-1)//2, p) == p-1
        print(f"s={s}, n={n}, p={p}, e={e}, j={j}, order={order}, resultant={result}")
    assert pow(-39, (877-1)//2, 877) == 876 and 877 % 4 == 1
    for p in (103, 179, 877):
        assert norm(geom(2, p), p) == 5*pow(2, -1, p) % p
        assert norm(geom(3, p), p) == 13*pow(4, -1, p) % p
    n = 1815**2
    count = 0
    for p in primes_to(n//2):
        if p <= 3 or p % 8 != 3:
            continue
        q = p
        while q*p <= n:
            q *= p
        if 2*q <= n < 3*q:
            assert pow(-2, (n+1)//2, p) != 1
            count += 1
    print(f"{len(g)**2} strong divisibility pairs; {checks} prime-power tests; "
          f"{count} exhaustive Band-2 inverse candidates rejected")


if __name__ == "__main__":
    main()
