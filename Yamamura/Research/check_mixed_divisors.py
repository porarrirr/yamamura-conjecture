"""Exact controls for MixedDivisors. Run with Python 3.12 and SymPy 1.14."""
from bisect import bisect_right
from itertools import accumulate
from math import exp, gcd, isqrt, log, prod

from sympy import divisors, factorint, nextprime, primerange, totient


def atoms_to(limit):
    """Strip all primes dividing d. The remaining primes have order 2d for 2."""
    atoms = {}
    imprimitive, mixed = [], 0
    for d in range(3, limit + 1, 2):
        lower = prod(atoms[e] for e in divisors(d) if 1 < e < d)
        atoms[d], rem = divmod((1 << d) + 1, 3 * lower)
        assert rem == 0 and 0 < atoms[d] <= 3 ** int(totient(d))
        part = atoms[d]
        if gcd(d, part) > 1:
            imprimitive.append(d)
        while (g := gcd(d, part)) > 1:
            part //= g
        assert (isqrt(part) ** 2 == part) == (d == 3)
        f = factorint(d)
        mixed += len(f) >= 2 and max(f.values()) > 1
    print(f"atoms {len(atoms)}, mixed with repetitions {mixed}, "
          f"imprimitive {len(imprimitive)}, first {imprimitive[:8]}")
    return atoms


def probes(n, j):
    p = n // (j + 1)
    while True:
        p = int(nextprime(p))
        assert 3 <= p < 2**64 and j * p <= n < (j + 1) * p
        yield p


def test_supply(n, budget):
    """Test every signed nonsquare in the height range, including negatives."""
    cap = 3**budget
    targets = [a for a in range(-cap, cap + 1) if a < 0 or isqrt(a)**2 != a]
    for j in (1, 2):
        left = targets
        for i, p in enumerate(probes(n, j), 1):
            assert p > cap
            left = [a for a in left if pow(a, (p - 1) // 2, p) == 1]
            if not left:
                print(f"band {j}: {len(targets)} signed nonsquares, {i} primes, last {p}")
                break
            assert i < 100


def insert(basis, word):
    while word:
        pivot = word.bit_length() - 1
        if pivot not in basis:
            basis[pivot] = word
            return
        word ^= basis[pivot]


def actual_rank(n, atoms):
    """Test all conductor products, using the invertible divisor transform."""
    dd = divisors(n)[1:]
    assert len(dd) == 944 and n >> (n.bit_length() - 3) == 6
    basis = {}
    checked = detected = 0
    first = None
    for i, p in enumerate(probes(n, 2), 1):
        bits = 0
        for j, d in enumerate(dd):
            # Product over 1 < e | d of Φ_e(-2) is (2^d + 1) / 3.
            value = (1 + pow(2, d, p)) * pow(3, -1, p) % p
            if i <= 4 and d in atoms:
                assert value == prod(atoms[e] for e in divisors(d) if e > 1) % p
                checked += 1
            chi = pow(value, (p - 1) // 2, p)
            assert chi in (1, p - 1)
            bits |= (chi == p - 1) << j
        if bits >> (len(dd) - 1):
            first = first or p
            detected += 1
        insert(basis, bits)
        if len(basis) == len(dd):
            print(f"rank {len(basis)}, rows {i}, last {p}, checks {checked}, "
                  f"full negatives {detected}, first {first}")
            break
        assert i < 1024


def saddle(factors, budget):
    """Return the minimum F with s >= 0, using the sign of F'."""
    terms = [[j * log(p) for j in range(2*a + 1)] for p, a in factors.items()]

    def evaluate(s):
        log_z, mean = 0.0, 0.0
        for costs in terms:
            weights = [exp(-s * v) for v in costs]
            z = sum(weights)
            log_z += log(z)
            mean += sum(x*w for x, w in zip(costs, weights)) / z
        value = (log_z + s * log(budget)) / (1 + s)
        return value, log(budget) - log_z - (1+s) * mean

    if budget == 1:
        return 0.0
    if evaluate(0)[1] >= 0:
        return evaluate(0)[0]
    lo, hi = 0.0, 1.0
    while evaluate(hi)[1] < 0:
        hi *= 2
    for _ in range(60):
        mid = (lo + hi) / 2
        if evaluate(mid)[1] < 0:
            lo = mid
        else:
            hi = mid
    return evaluate(hi)[0]


def compare_budgets():
    """Exhaust all costs in each sample and compare with the factored estimate."""
    roots = list(range(3, 2000, 2))
    roots += [3**40, 3**6 * 5**2 * 11**3, 2627625, prod(primerange(3, 20))]
    total, gaps = 0, []
    for m in roots:
        f = factorint(m)
        costs = [1]
        for p, a in f.items():
            options = [1] + [(p-1)*p**j for j in range(2*a)]
            costs = [v*w for v in costs for w in options]
        costs = list(accumulate(sorted(costs)[1:]))
        assert costs[-1] == m*m - 1
        k = len(f)
        for b in sorted({1, 2, max(1, m//10), m, m*10, m*m-1, m*m}):
            exact = 1 + bisect_right(costs, b)
            estimate = saddle(f, b)
            gap = log(exact) - estimate
            assert -log(128*k*(k+1)) - 1e-9 <= gap <= log(2*(k+1)) + 1e-9
            gaps.append(gap)
            total += 1
            if m == 2627625 and b == m//10:
                print(f"m {m}, B {b}, K {exact-1}, exp(F) {exp(estimate):.4f}")
    print(f"budget comparisons {total}, roots {len(roots)}, "
          f"log gaps [{min(gaps):.5f}, {max(gaps):.5f}]")


def main():
    compare_budgets()
    atoms = atoms_to(8191)
    n = (3 * 5**3 * 7**2 * 11 * 13)**2
    assert n == 2627625**2
    test_supply(n, 10)
    actual_rank(n, atoms)


if __name__ == "__main__":
    main()
