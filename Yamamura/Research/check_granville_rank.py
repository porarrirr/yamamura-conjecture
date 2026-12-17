"""Finite checks for odd cyclotomic indices and the totient budget.

Run with Python 3.12 and SymPy 1.14. All arithmetic is integral.
The rank example uses the illustrative budget m, without asserting an
effective threshold or any particular constant in the asymptotic result.
"""
from math import gcd, isqrt, lcm, prod

from sympy import Poly, Symbol, cyclotomic_poly, divisors, factorint, isprime, nextprime

X = Symbol("X")


def check_atoms():
    atoms = {}
    witnesses = mixed = 0
    for d in range(3, 500, 2):
        a = int(cyclotomic_poly(d, X, polys=True).eval(-2))
        atoms[d] = a
        assert a > 0
        assert 3 * prod(atoms[i] for i in divisors(d) if i > 1) == 2**d + 1
        if d == 3:
            assert a == 3
            continue
        factors = factorint(d)
        mixed += len(factors) > 1 and max(factors.values()) > 1
        # Every prime dividing a has order 2e with e | d. For e < d
        # it divides some 2^(d/q)+1 with q prime dividing d. Remove
        # all powers, including those beyond the depth at that index.
        rest = a
        for q in factors:
            lower = 2 ** (d // q) + 1
            while (g := gcd(rest, lower)) > 1:
                rest //= g
        assert isqrt(rest) ** 2 != rest
        if d <= 99:
            # Also recover an individual witness, without factoring
            # any of the large residual integers above the cutoff.
            for p, v in factorint(rest).items():
                if v % 2:
                    assert isprime(p) and a % p**v == 0 and a % p**(v+1) != 0
                    assert pow(2, 2*d, p) == 1
                    assert all(pow(2, 2*d//q, p) != 1 for q in factorint(2*d))
                    witnesses += 1
                    break
            else:
                raise AssertionError(d)
    print("atom identities, private parts, mixed repeated, explicit primes:",
          len(atoms), len(atoms)-1, mixed, witnesses)


def literal_resultants():
    checked = 0
    for m in (5, 7, 9, 15):
        n = m*m
        den = lcm(*range(1, n+1))
        # Build the cleared logarithm before reducing modulo any prime.
        a = Poly.from_list([den//j for j in range(n, 0, -1)] + [den], X)
        for d in divisors(n)[1:]:
            f = cyclotomic_poly(d, X, polys=True)
            if d > 81:
                continue
            r = int(f.resultant(a))
            for p in range(n//3 + 1, n//2 + 1):
                if p >= 5 and isprime(p):
                    assert r % p == (pow(den//(2*p), f.degree(), p) * int(f.eval(-2))) % p
                    checked += 1
    print("integer resultant congruences:", checked)


def rank_example():
    qs = (3, 5, 7, 11, 13, 17, 29)
    m = prod(qs)
    n = m*m
    assert n >> (n.bit_length()-3) == 6

    def phi(d):
        return prod(q*(q-1) if d % (q*q) == 0 else q-1 for q in qs if d % q == 0)

    costs = sorted((phi(d), d) for d in divisors(n)[1:])
    cols, cost = [], 0
    for weight, d in costs:
        if cost + weight > m:
            break
        cols.append(d)
        cost += weight
    assert cost <= m < cost + costs[len(cols)][0]
    cols.sort()
    index = {d: i for i, d in enumerate(cols)}
    # The set of cheapest indices here is closed under nontrivial divisors.
    # Invert the cumulative signs of (2^d+1)/3 one prime at a time.
    steps = [[(i, index[d//q]) for i, d in reversed(list(enumerate(cols)))
              if q != d and d % q == 0] for q in qs]
    pivots = {}
    p = n//3
    detected = 0
    for _ in range(500):
        p = int(nextprime(p))
        assert isprime(p) and 2*p <= n < 3*p

        def bit(d):
            sign = pow(3*(pow(2, d, p)+1), (p-1)//2, p)
            assert sign in (1, p-1)
            return int(sign == p-1)

        bits = [bit(d) for d in cols]
        for step in steps:
            for i, j in step:
                bits[i] ^= bits[j]
        # Add the full cumulative product as one further column.
        bits.append(bit(n))
        detected += bits[-1]
        row = sum(b << i for i, b in enumerate(bits))
        while row:
            j = row.bit_length() - 1
            if j not in pivots:
                pivots[j] = row
                break
            row ^= pivots[j]
    assert len(pivots) == len(cols)+1
    repeated = sum(any(d % (q*q) == 0 for q in qs) for d in cols)
    print("m, n, cost, columns, repeated, full rank with top, top negatives:",
          m, n, cost, len(cols), repeated, len(pivots), detected)


if __name__ == "__main__":
    check_atoms()
    literal_resultants()
    rank_example()
