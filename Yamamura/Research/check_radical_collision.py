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
    good = []
    for p in primes(3000):
        if p == 2:
            continue
        by_order = {}
        for x in range(2, p):
            # Only roots with odd order can occur.
            if pow(x, (p-1)//gcd(p-1, 1 << (p-1).bit_length()), p) != 1:
                continue
            if x in by_order:
                continue
            y, subgroup = x, {1}
            while y != 1:
                subgroup.add(y)
                y = y*x % p
            r = len(subgroup)
            if r in by_order.values():
                continue
            for a in range(1, r):
                if gcd(a, r) == 1:
                    by_order[pow(x, a, p)] = r
            tested += 1
            if all(Z(1-y).jacobi(p) == -1 for y in subgroup if y != 1):
                assert (p-1) % (4*r) == 0
                assert p >= 4*r*(r-2)+1
                assert p >= (2*r-2+Z(2).jacobi(p))**2
                good.append((r, p))
    assert (3, 13) in good
    print("prime fields", tested, len(good), "sharp", [(r,p) for r,p in good if p == 4*r*(r-2)+1])


def block_check(m, blocks, expected):
    """A^{-1} modulo the derivative gives the largest Smith factor and the trace."""
    n = m*m
    M = 1 << (n.bit_length()-1)
    assert 3*M < 2*n < 4*M
    L = Z(lcm(*range(1, n+1)))
    G = Poly([1]*n)
    A = Poly([L]+[L//i for i in range(1, n+1)]) % G
    one, inv, rem = RatPoly(A).xgcd(RatPoly(G))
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
        print("common-site bound", 4*n*n+1)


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
