"""Check the conductor bound with a deterministic choice from odd orders."""
from math import gcd, lcm, prod


def factors(n):
    result = {}
    q = 2
    while q * q <= n:
        while n % q == 0:
            result[q] = result.get(q, 0) + 1
            n //= q
        q += 1
    if n > 1:
        result[n] = 1
    return result


def divisors(n):
    ds = [1]
    for r, a in factors(n).items():
        ds = [d * r**i for d in ds for i in range(a + 1)]
    return ds


def order(x, n):
    f = n
    for r in factors(n):
        f = f // r * (r - 1)
    for q in factors(f):
        while f % q == 0 and pow(x, f // q, n) == 1:
            f //= q
    return f  # includes f = 1 for modulus one


def check(m, limit):
    n = m * m
    primes = list(factors(m))
    ds = divisors(n)
    cases = improved = 0
    for x in range(1, limit + 1):
        if gcd(x, m) != 1:
            continue
        local = {r: order(x, r) for r in primes}
        odd = {r: v // (v & -v) for r, v in local.items()}
        g = lcm(*odd.values())
        marked = {next(r for r in primes if odd[r] % q**a == 0)
                  for q, a in factors(g).items()}
        assert lcm(*(odd[r] for r in marked)) == g
        top = order(x, n)
        for d in ds:
            # The largest eligible U gives the strongest inequality.
            u = prod(r for r in primes if d % r and r not in marked
                     and 2 * odd[r] % local[r] == 0)
            assert top * u <= 2 * order(x, d) * (n // d), (m, x, d, u)
            cases += 1
            improved += u > 2
    return cases, improved


if __name__ == "__main__":
    results = [check(m, m*m) for m in range(3, 102, 2)]
    results += [check(m, 1000) for m in (1155, 15015, 45045)]
    print("tests, strict gains over n/d:", *(sum(col) for col in zip(*results)))
