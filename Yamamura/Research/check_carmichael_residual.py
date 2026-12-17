"""Search by normalized exponent, without imposing any bound on m.

CPython 3.12, standard library. Every accepted large prime is certified
using its already factored predecessor. An inconclusive test stops the run.
"""
from collections import Counter
from functools import lru_cache
from math import gcd, isqrt, lcm, prod

from check_carmichael_exception_list import factor


def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def sieve(limit):
    flags = bytearray([1]) * (limit + 1)
    for i in range(2, isqrt(limit) + 1):
        if flags[i]:
            flags[i * i::i] = bytes((limit - i * i) // i + 1)
    return [i for i in range(2, limit + 1) if flags[i]]


PRIMES = sieve(10000)


@lru_cache(maxsize=30000)
def is_prime(p, bases):
    # The bases are known primes, including all prime divisors of p-1.
    for r in PRIMES:
        if r * r > p:
            return True
        if p % r == 0:
            return False
        if r >= 67:
            break
    if pow(2, p - 1, p) != 1:
        return False
    rest = p - 1
    todo = set()
    for r in bases:
        if rest % r == 0:
            todo.add(r)
            while rest % r == 0:
                rest //= r
    require(rest == 1, ("predecessor", p, bases))
    # For each prime divisor l of p, these witnesses force p-1 | l-1.
    for a in range(2, min(p, 500)):
        if pow(a, p - 1, p) != 1:
            return False
        for r in tuple(todo):
            g = gcd(pow(a, (p - 1) // r, p) - 1, p)
            if g == 1:
                todo.remove(r)
            elif g < p:
                return False
        if not todo:
            return True
    raise ArithmeticError(("no decision", p, todo))


def witness(m):
    n = m * m
    if m < 1284239:
        return -1  # OddSquare.symmetric_prefix
    if n >> (n.bit_length() - 3) != 6:
        return 0  # OddSquare.outside
    for p in PRIMES[2:]:
        # Find p^e <= n/2 < p^(e+1) by integer division.
        v = n // 2
        if p > v:
            break
        power = p
        while power * p <= v:
            power *= p
        if n < 3 * power:
            a = 3 * (pow(2, n, p) + 1)
            if pow(a, (p - 1) // 2, p) == p - 1:
                return p  # OddSquare.Detects
    raise ArithmeticError(("no second-band witness", m))


def check_witness(m, p):
    # Recheck using base-p leading digit and explicit quadratic residues.
    require(m >= 3 and m % 2 == 1, ("odd root", m))
    if p == -1:
        require(m < 1284239, ("prefix", m))
        return
    n = m * m
    if p == 0:
        require(n // (2**(n.bit_length() - 3)) != 6, ("outside", m))
        return
    require(p >= 5 and factor(p) == ((p, 1),), ("prime", p))
    lead = n
    while lead >= p:
        lead //= p
    require(n >= p and lead == 2, ("band", m, p))
    a = 3 * (2**(n % (p - 1)) + 1) % p
    require(all(x*x % p != a for x in range((p + 1)//2)), ("square", m, p))


def run(t, limit):
    stats = Counter()
    largest = [1, (), 0]
    top_probe = [0, 0]

    def visit(u, path, tu, exponent):
        # tu is the factorization of t*u. exponent is lambda(u^2).
        require(prod(r**a for r, a in tu.items()) == t * u, ("factors", u))
        require((t * u) % exponent == 0, ("exponent", u))
        if t * u == exponent:
            p = witness(u)
            check_witness(u, p)
            stats["roots"] += 1
            stats["prefix" if p == -1 else "outside" if p == 0 else "band2"] += 1
            stats["large"] += int(u >= 2**64)
            stats["large_band2"] += int(u >= 2**64 and p > 0)
            if u > largest[0]:
                largest[:] = [u, path, p]
            if p > top_probe[0]:
                top_probe[:] = [p, u]
        if len(path) == limit:
            return
        prev = path[-1][0] if path else 2
        ds = [1]
        for r, a in tu.items():
            ds = [d * r**i for d in ds for i in range(a + 1)]
        for d in ds:
            p = d + 1
            if p <= prev or p % 2 == 0 or not is_prime(p, tuple(tu)):
                continue
            for a in range(1, tu.get(p, 0) + 2):
                visit(u * p**a, path + ((p, a),), {**tu, p: tu.get(p, 0) + a},
                      lcm(exponent, p**(2 * a - 1) * (p - 1)))

    visit(1, (), dict(factor(t)), 1)
    return stats, largest, top_probe


if __name__ == "__main__":
    # T(1)=1 and all larger odd roots have even T.
    total = Counter()
    for lo, hi, k in [(2, 2, None), (4, 4, 7), (6, 10, 6), (12, 24, 5), (26, 96, 4)]:
        subtotal = Counter()
        big = [0]
        probe = [0]
        for t in range(lo, hi + 1, 2):
            counts, record, test = run(t, k)
            subtotal.update(counts)
            big = max(big, record)
            probe = max(probe, test)
        total.update(subtotal)
        print(lo, hi, k, dict(subtotal), "largest", big, "max probe", probe, flush=True)
    require(total == Counter(roots=120442, prefix=6833, outside=88167, band2=25442,
                             large=14004, large_band2=3139), ("totals", total))
    print("total", dict(total))
