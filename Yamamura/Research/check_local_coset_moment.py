"""Exact finite checks for local-coset-moment.md. Uses only Python 3.12."""

from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd, isqrt, lcm


def primes(n):
    return [p for p in range(2, n+1) if all(p % i for i in range(2, isqrt(p)+1))]


def divisors(n):
    return [d for d in range(1, n+1) if n % d == 0]


def fractions():
    groups = short = lengths = 0
    for r in primes(67)[1:]:
        n = r*r
        tau = [0] * (n+1)
        for i in range(1, n+1):
            for j in range(i, n+1, i):
                tau[j] += 1
        div_bound = max(tau)
        # H_n <= bit_length(n) by dyadic blocks starting with 1.
        a = n.bit_length()
        for f in divisors(r-1):
            groups += 1
            # x and y are in the same coset exactly when x^f = y^f.
            classes = defaultdict(list)
            K = [0]
            R = [0]
            for x in range(1, n+1):
                coprime = 0
                count = 0
                if x % r:
                    c = classes[pow(x, f, n)]
                    coprime = 2 * sum(gcd(y, x) == 1 for y in c) + (x == 1)
                    count = 2 * len(c) + 1
                    c.append(x)
                K.append(K[-1]+coprime)
                R.append(R[-1]+count)
                assert K[x] <= 2*f*(1+x*x//n)
            M = max(Fraction(K[x], x) for x in range(1, r+1))
            assert M <= 2*div_bound**2*a or n*M**4 <= 128*div_bound**2*a*f**3
            for x in range(1, n+1):
                lengths += 1
                assert n*R[x]*M.denominator <= a*x*(
                    n*M.numerator + 4*f*x*M.denominator)
                if x <= r:
                    short += 1
                    assert R[x]**2 <= div_bound**2 * R[x*x]
                    assert R[x] == sum(K[x//g] for g in range(1, x+1) if g % r)
                    direct = sum(1 for i in range(1, x+1) for j in range(1, x+1)
                                 if i % r and j % r and (pow(i, f, n)-pow(j, f, n)) % n == 0)
                    assert direct == R[x]
    print("subgroups, short lengths, all lengths:", groups, short, lengths)


def order(x, d):
    if d == 1:
        return 1
    k, y = 1, x % d
    while y != 1:
        k += 1
        y = y*x % d
    return k


def mixed():
    """Check the three squared-frequency terms in the mixed case.

    The comparison uses Z=t and is raised to power 160. The trivial
    bound handles f^3 <= r^2. We include every f,g, not just lifted ones.
    """
    cases = 0
    for r in primes(113)[1:]:
        for s in primes(r-1)[1:]:
            for f in divisors(r-1):
                for g in divisors(s-1):
                    cases += 1
                    # Upper bound on the other local RMS is min(g,sqrt(s)).
                    u2 = min(g*g, s)
                    t = lcm(f, g*s)//s
                    limit = (r*s)**112
                    if f**3 <= r**2:
                        assert f**160*u2**80 <= limit
                        continue
                    assert u2 <= t*t and f <= s*t
                    # min(t^-1 f^(3/4) r^(-1/2), f^(1/2) r^-1)
                    assert u2**80 * min(r**100*f**50, r**80*f**40*t**40) <= limit*t**40
                    # t^-1 f^(3/8) r^(-1/4)
                    assert u2**80*r**110*f**35 <= limit*t**40
                    # f/r^2
                    assert u2**80*r**40*f**60 <= limit
    print("mixed local orders:", cases)


def partitions():
    units = classes = 0
    counts = Counter()
    for m in range(3, 82, 2):
        roots = [r for r in primes(m) if m % r == 0]
        if len(roots) > 2:
            continue
        n = m*m
        for d in divisors(n):
            if d == 1 or (n//d)**2 > m:
                continue
            D = n//d
            observed = Counter()
            allowed = {}
            for x in range(1, d+1):
                if gcd(x, d) > 1:
                    continue
                units += 1
                fprod = B = F = 1
                key = []
                for r in roots:
                    q = 1
                    while d % (q*r) == 0:
                        q *= r
                    if q == 1:
                        key.append((1, 1))
                        continue
                    f = order(x, r)
                    modulus = r
                    while modulus < q and pow(x, f, modulus*r) == 1:
                        modulus *= r
                    key.append((f, modulus))
                    b = q//modulus
                    fprod *= f
                    B *= b
                    F = lcm(F, b*f)
                assert pow(x, F, d) == 1
                assert F % B == 0
                t = F//B
                assert D*fprod**3 <= n*t**3
                k = tuple(key)
                observed[k] += 1
                allowed[k] = B*fprod
                if x*F <= n:
                    counts[("in range",)] += 1
                    assert x*t <= (d//B)*D
            for k, value in observed.items():
                classes += 1
                assert value <= allowed[k]
    print("unit representatives, local classes, in range:", units, classes, counts[("in range",)])


if __name__ == "__main__":
    fractions()
    mixed()
    partitions()
