"""Exact controls for primes of odd order on the two sides of a conductor cut."""
from math import lcm

from sympy import Symbol, isprime, nextprime, primerange, resultant


def order_data(q):
    u = q - 1
    while u % 2 == 0:
        u //= 2
    return u, [a for a in range(1, q) if pow(a, u, q) == 1]


def eligible(n, q):
    u, classes = order_data(q)
    assert isprime(q) and len(classes) == u and n < 2**64
    yield q
    for a in classes:
        for p in range(a, n + 1, q):
            if p == 2 or (p % 2 and isprime(p)):
                yield p


def harmonic_contact(n, t, p):
    """Does the first product vanish? Test Q_t against H_j in F_p[X]."""
    power = p
    while power * p <= n:
        power *= p
    j = n // power
    assert 0 < j < p
    if j == 1:
        return False
    # Reduce H_j/X modulo X^t - 1 before taking the gcd with Q_t.
    g = [0] * t
    for i in range(1, j + 1):
        g[(i - 1) % t] += pow(i, -1, p)
    f = [1] * t
    g = [x % p for x in g]
    while True:
        while g and not g[-1]:
            g.pop()
        if not g:
            return len(f) > 1
        if len(g) == 1:
            return False
        inv = pow(g[-1], -1, p)
        while len(f) >= len(g):
            z = f[-1] * inv % p
            a = len(f) - len(g)
            for i, c in enumerate(g):
                f[a+i] = (f[a+i] - z*c) % p
            f.pop()
        f, g = g, f


def low_norm(n, t):
    """Direct integral resultant, reducing modulo X^t - 1 over Z."""
    x = Symbol('X')
    den = lcm(*range(1, n + 1))
    a = [den] + [0]*(t - 1)
    for i in range(1, n + 1):
        a[i % t] += den // i
    return int(resultant(sum(x**i for i in range(t)),
                         sum(c*x**i for i, c in enumerate(a)), x))


def main():
    checks = hits = 0
    for b, q in [(3, 5), (3, 7), (3, 11), (5, 7), (3, 13)]:
        n, t = (b*q)**2, b*b
        r = low_norm(n, t)
        for p in primerange(2, n+1):
            assert harmonic_contact(n, t, p) == (r % p == 0)
            checks += 1
            hits += r % p == 0
    print(f"direct norm checks {checks}, zeros {hits}")
    for b, q in [(3, 449), (5, 257), (7, 257), (5, 65537)]:
        n, t = (b*q)**2, b*b
        assert n >> (n.bit_length()-3) == 6
        count, possible = 0, []
        for p in eligible(n, q):
            count += 1
            if harmonic_contact(n, t, p):
                possible.append(p)
        assert not possible, (b, q, possible)
        # Compute second-band signs of the low product and the full product.
        low = full = None
        p = n // 3
        while not (low and full):
            p = int(nextprime(p))
            assert 3 < p < n//2
            for d in (t, n):
                if pow(3*(pow(2, d, p)+1), (p-1)//2, p) == p-1:
                    if d == n:
                        full = full or p
                    else:
                        low = low or p
        print(f"b {b}, q {q}, n {n}, candidates {count}, "
              f"possible {sorted(possible)}, low {low}, full {full}")


if __name__ == "__main__":
    main()
