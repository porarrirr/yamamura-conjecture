"""Exact checks for the all-radical bound. Python 3.12, python-flint 0.9.0."""
from math import gcd, lcm, prod

from flint import fmpq_poly as RatPoly, fmpz as Z, fmpz_poly as Poly, nmod_poly


def primes(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    for p in range(2, limit + 1):
        if sieve[p]:
            yield p
            sieve[p*p::p] = bytes(max(0, (limit-p*p)//p+1))


def prime_power(n, p):
    t = p
    while t*p <= n:
        t *= p
    return t


def check_fields():
    """Check every odd-order subgroup of size >1 in the indicated prime fields."""
    tested = 0
    good = {-1: [], 1: []}
    for p in primes(3000):
        if p == 2:
            continue
        odd = p-1
        while odd % 2 == 0:
            odd //= 2
        seen = set()
        for x in range(2, p):
            if x in seen or pow(x, odd, p) != 1:
                continue
            y, subgroup = x, {1}
            while y != 1:
                subgroup.add(y)
                y = y*x % p
            r = len(subgroup)
            seen.update(pow(x,a,p) for a in range(1,r) if gcd(a,r) == 1)
            tested += 1
            signs = {int(Z(1-y).jacobi(p)) for y in subgroup if y != 1}
            if len(signs) == 1:
                assert (p-1) % (4*r) == 0
                assert p >= 4*r*(r-2)+1
                assert p >= (2*r-2+Z(2).jacobi(p))**2
                good[signs.pop()].append((r, p))
    assert (3, 13) in good[-1]
    print("prime fields", tested, len(good[-1]), len(good[1]), "sharp",
          [(r,p) for r,p in good[-1]+good[1] if p == 4*r*(r-2)+1])


def check_commuting_rows():
    """All pairs of odd subsets of the six nonzero exponents modulo 7."""
    q = 7
    odd_sets = [[i+1 for i in range(q-1) if (mask >> i) & 1]
                for mask in range(1 << (q-1)) if mask.bit_count() % 2]
    count = 0
    for p in (197, 491, 883):
        assert Z(p).is_prime() and (p-1) % (q*q) == 0
        z = next(i for i in range(2,p) if pow(i,q,p) == 1)
        values = [int(Z(1-pow(z,i,p)).jacobi(p)) for i in range(q)]
        for U in odd_sets:
            for V in odd_sets:
                rows = [prod(values[i*j % q] for j in V) for i in U]
                cols = [prod(values[i*j % q] for i in U) for j in V]
                assert prod(rows) == prod(cols)
                assert len(set(rows)) > 1 or len(set(cols)) > 1 or rows[0] == cols[0]
                count += 1
    print("commuting rows", count)


def check_pair_minima():
    """Enumerate the two-number congruence test, without any primality assumption."""
    for q in primes(500):
        if q < 7:
            continue
        n = q*q
        options = [2*k*n+1 for k in range(1,65) if k % 3 != 1]
        least = min(a*b for a in options for b in options if a < b and a*b%8 == 1)
        assert least == (4*n+1)*(12*n+1)
        assert (4*n*(n+3)+1)*(2*q-1) > least
        assert (4*n+1)**3 > least
        assert min(x for x in options if x%8 == 1) == 16*n+1


def block_check(m, blocks, expected):
    """A^{-1} modulo the derivative gives the largest Smith factor and the trace."""
    n = m*m
    M = 1 << (n.bit_length()-1)
    assert 3*M < 2*n < 4*M
    L = Z(lcm(*range(1, n+1)))
    G = Poly([1]*n)
    A = Poly([L]+[L//i for i in range(1, n+1)]) % G
    one, inv, _ = RatPoly(A).xgcd(RatPoly(G))
    assert one == 1
    # Verify the scaled inverse by an independent polynomial multiplication.
    b, t = inv.numer(), inv.denom()
    assert A*b % G == t
    W = G.resultant(A)
    assert W > 0 and W % t == 0
    D = W // t
    J = D*(n*b[0] - b(1))
    H = W.gcd(J)
    assert (W.bit_length(), int(D), int(H)) == expected
    assert prod(Poly.cyclotomic(d) for ds in blocks.values() for d in ds) == G
    escaping = []
    for r, ds in blocks.items():
        R = prod(Poly.cyclotomic(d).resultant(A) for d in ds)
        assert W % R == 0
        if R.gcd(H) == 1:
            assert not R.is_square()
            escaping.append(r)
    print("exact", m, W.bit_length(), D, H, "coprime blocks", escaping)
    return escaping


def check_prime_power(q, a, expected):
    """Check the marked levels and all small prime coranks at m=q^a."""
    n = q**(2*a)
    M = 1 << (n.bit_length()-1)
    assert 3*M < 2*n and 4*n < 7*M
    pp = {p: prime_power(n, p) for p in primes(n)}
    A1 = prod(P % q for p,P in pp.items() if p != q) % q
    e = (prod(P % 4 for p,P in pp.items() if p != 2) % 4 - 1)//2
    assert Z((-1)**e * A1).jacobi(q) == -1
    hits = []
    # At p=q only the single term at n survives and is a unit at every root.
    for p,P in pp.items():
        if p == q or n//P == 1:
            continue
        f = nmod_poly([pow(i, -1, p) for i in range(1, n//P+1)], p)
        X = nmod_poly([0, 1], p)
        previous = int(f(1) == 0)
        for j in range(1, 2*a+1):
            k = f.gcd(X.pow_mod(q**j, f)-1).degree()
            if k > previous:
                hits.append((p, j, k-previous))
            previous = k
    assert hits == expected
    print("small primes", q, a, len(pp), A1, e, hits)
    if q in (41, 227):
        assert q % 3 == 2 and 2*pp[3] <= n
        print("common-site bound", (4*n+1)*(12*n+1))


def check_lift():
    q, n, p = 13, 13**4, 677
    roots = [x for x in range(1, p) if pow(x, q*q, p) == 1 and pow(x, q, p) != 1
             and sum(pow(x, i, p) * pow(i, -1, p) for i in range(1, n//p+1)) % p == 0]
    assert len(roots) == 1
    x = pow(roots[0], p, p*p)
    assert pow(x, q*q, p*p) == 1
    value = p
    power = 1
    for j in range(1, n+1):
        power = power*x % (p*p)
        if j % p:
            value += power*p*pow(j, -1, p*p)
        else:
            value += power*pow(j//p, -1, p*p)
    value %= p*p
    assert value % p == 0 and value != 0
    print("lift", roots[0], x, value//p)


if __name__ == "__main__":
    check_fields()
    check_commuting_rows()
    check_pair_minima()
    check_prime_power(13, 2, [(313,1,1), (677,2,1), (1171,1,1), (2939,1,1)])
    check_lift()
    check_prime_power(41, 1, [(83,1,1)])
    check_prime_power(227, 1, [])
    assert block_check(5, {5:[5,25]}, (830,31,31)) == []
    assert block_check(7, {7:[7,49]}, (3425,1,1)) == [7]
    assert block_check(15, {3:[3,9], 5:[5,25], 15:[15,45,75,225]},
                       (70094,2187,2187)) == [5,15]
    assert block_check(21, {3:[3,9], 7:[7,49], 21:[21,63,147,441]},
                       (279393,1,1)) == [3,7,21]
