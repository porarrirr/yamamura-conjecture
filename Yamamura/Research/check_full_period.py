"""Exact period and second-band controls. No approximation of logarithms."""
from collections import Counter
from math import gcd, prod
from sympy import divisors, factorint, n_order, primerange, totient


def tests(P, b, c):
    """For finite controls take r > P^(3/5), k < r and j <= P^(2/5)."""
    for p in primerange(P + 1, 2 * P + 1):
        r = max(factorint(p - 1))
        k = (p - 1) // r
        if r**5 <= P**3 or k >= r or b*c % r == 0 or pow(2, k, p) == 1:
            continue
        u = int(totient(k))
        t = int(n_order(pow(b*b, u, r), r))
        j = (r - 1) // t
        if j**5 <= P**2:
            yield p, r, k, j, u*t


def sign(p, n):
    a = 3 * (1 + pow(2, n, p))
    z = pow(a, (p - 1)//2, p)
    assert z in (1, p-1)
    return 1 if z == 1 else -1


def control(P, H, b, c):
    rows = list(tests(P, b, c))
    assert rows
    tags, periods, counts = set(), [], Counter()
    t0 = (2*P).bit_length()
    for p, r, k, j, T in rows:
        assert 0 < T <= p-1 and T*j == int(totient(k))*(r-1)
        assert (k, j, T) not in tags
        tags.add((k, j, T))
        periods.append(T)
        counts.update(divisors(T))
        x = c*c*pow(b*b, t0, p-1) % (p-1)
        for _ in range(T):
            assert x % r and x*pow(b*b, T, p-1) % (p-1) == x
            sign(p, x)
            x = x*b*b % (p-1)

    # Count all ordered pairs of coincident rational frequencies in two ways.
    mass = sum(gcd(a, b1) for a in periods for b1 in periods)
    assert mass == sum(int(totient(d))*z*z for d, z in counts.items())
    mult = max(Counter(periods).values())
    assert mult <= max(row[2] for row in rows)*max(row[3] for row in rows)
    assert all(z*d <= 2*P*mult for d, z in counts.items())
    assert mass <= len(rows)*max(len(divisors(t)) for t in periods)*mult*(2*P)

    # Track p^e <= n/2 < p^(e+1) by integer multiplication.
    powers = {p: 1 for p, *_ in rows}
    n = c*c*b**(2*t0)
    misses, active, negative, minimum = 0, 0, 0, len(rows)
    for t in range(t0, t0+H):
        witnesses = 0
        for p, r, k, j, T in rows:
            y = powers[p]
            while 2*p*y <= n:
                y *= p
            powers[p] = y
            if y > 1 and n < 3*y:
                assert 2*y <= n
                a = c*c*pow(b*b, t0 + (t-t0) % T, p-1) % (p-1)
                assert n % (p-1) == a
                active += 1
                witnesses += sign(p, a) < 0
        misses += witnesses == 0
        minimum = min(minimum, witnesses)
        negative += witnesses
        n *= b*b
    print(P, H, b, c, len(rows), sum(periods), mult, mass, active, negative, misses, minimum)


def ranks(P, t, c, J):
    """At a third-quarter degree use every nontrivial conductor, in increasing order."""
    m = c * 3**t
    n = m*m
    assert m >= 1284239 and n >> (n.bit_length()-3) == 6
    ds = divisors(n)[1:]
    subs = {d: [a for a in ds if a < d and d % a == 0] for d in ds}
    rows = list(tests(P, 3, c))
    hist, pivots, negative = Counter(), {}, []
    for p, r, *_ in rows:
        y = p
        while 2*p*y <= n:
            y *= p
        if not 2*y <= n < 3*y:
            continue
        assert n % r
        # Recover the sign of R_d from V_d. Independently check the
        # cyclotomic evaluation by dividing X^d - 1 at X = -2 modulo p.
        column, phi, vector = {}, {1: (-3) % p}, 0
        for d in ds:
            column[d] = sign(p, d) * prod(column[a] for a in subs[d])
            denom = phi[1] * prod(phi[a] for a in subs[d])
            phi[d] = (pow(-2, d, p) - 1) * pow(denom, -1, p) % p
            assert pow(phi[d], (p-1)//2, p) == column[d] % p
            vector = 2*vector + (column[d] < 0)
        while vector:
            j = vector.bit_length()
            if j not in pivots:
                pivots[j] = vector
                break
            vector ^= pivots[j]
        full = prod(column.values())
        assert full == sign(p, n)
        hist[(full,) + tuple(column[n // 3**a] for a in range(J))] += 1
        if full < 0:
            negative.append(p)
    assert len(pivots) == len(ds) and len(hist) == 2**(J+1)
    print(m, P, J, len(rows), sum(hist.values()), len(negative), min(negative),
          len(ds), len(pivots), len(hist), min(hist.values()), max(hist.values()))


def composite(b, c):
    """Exercise the composite R in the unrestricted-multiplier argument."""
    checked, largest, length = 0, 0, 0
    periods = Counter()
    for p in primerange(5, 8193):
        order = int(n_order(2, p))
        factors = [r for r, e in factorint(p-1).items()
                   if r%2 and e == 1 and (b*c)%r and order%r == 0]
        if len(factors) < 2:
            continue
        R = prod(factors)
        k = (p-1)//R
        v = int(totient(k))
        l = int(n_order(pow(b*b, v, R), R))
        T = int(totient(p-1))
        assert gcd(R, k) == 1 and T == v*int(totient(R)) and T%(v*l) == 0
        a = c*c*pow(b*b, 14, p-1)%(p-1)
        assert a*pow(b*b, v*l, p-1)%(p-1) == a
        for _ in range(v*l):
            assert gcd(a, R) == 1 and pow(2, a, p) != p-1
            a = a*b*b%(p-1)
        checked += 1
        largest = max(largest, len(factors))
        length += v*l
        periods[T] += 1
    print(b, c, checked, largest, length, max(periods.values()))


if __name__ == "__main__":
    print("P H b c primes period_sum max_fibre collisions active negative missed min_negative")
    for scale, length in [(128, 430), (512, 2436), (1024, 5792)]:
        for base, multiplier in [(3, 1), (5, 21), (7, 11)]:
            control(scale, length, base, multiplier)
    print("m P J primes active negative first_negative columns rank patterns min max")
    ranks(65536, 16, 1, 5)
    ranks(131072, 14, 35, 6)
    ranks(65536, 30, 7, 5)
    print("b c composite_primes max_factors reduced_period_sum max_totient_fibre")
    for base, multiplier in [(3, 1), (5, 21), (7, 11)]:
        composite(base, multiplier)
