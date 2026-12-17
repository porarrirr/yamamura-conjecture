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
        products = sorted(a*b for a in options for b in options if a < b and a*b%8 == 1)
        least = products[0]
        assert least == (4*n+1)*(12*n+1)
        improved = (4*n+1)*(16*n+1)
        assert products[1] > improved
        assert (4*n*(n+3)+1)*(2*q-1 if q > 7 else 27) > improved
        assert (4*n+1)**3 > improved
        assert min(x for x in options if x%8 == 1) == 16*n+1


def check_jacobi():
    """Coset sums with index four or twelve. These checks use exact integers."""
    for q, d, U, E in ((7, 4, 0, -1), (13, 4, 0, -1), (13, 12, -8, 7),
                       (41, 12, 0, -1), (73, 4, 0, -1), (73, 12, 40, -41)):
        n = q*q
        p = d*n+1
        assert Z(q).is_prime() and Z(p).is_prime()
        divisors = (2, q) if d == 4 else (2, 3, q)
        gen = next(g for g in range(2,p) if all(pow(g,(p-1)//l,p) != 1 for l in divisors))
        cosets = [0]*d
        x = 1
        for i in range(p-1):
            cosets[i % d] += int(Z(1-x).jacobi(p))
            x = x*gen % p
        assert (cosets[0], cosets[d//2]) == (U, E)
        c = sum(cosets[::4])-sum(cosets[2::4])
        e = sum(cosets[1::4])-sum(cosets[3::4])
        assert c*c+e*e == p
        if d == 4:
            assert c == 1
        else:
            # Twice the real and imaginary parts of J_1. The sqrt(3) terms cancel.
            assert cosets[1]-cosets[5]-cosets[7]+cosets[11] == 0
            assert cosets[2]+cosets[4]-cosets[8]-cosets[10] == 0
            real = [2,0,1,0,-1,0,-2,0,-1,0,1,0]
            imag = [0,1,0,2,0,1,0,-1,0,-2,0,-1]
            a2 = sum(x*y for x,y in zip(cosets,real))
            b2 = sum(x*y for x,y in zip(cosets,imag))
            assert a2*a2+b2*b2 == 4*p
            assert a2+c == 3*(U-E)
            if U-E == 1:
                assert (a2,c) == (6,-3)
                assert not Z(4*n+1).is_prime()
        print("cosets", q, d, p, U, E)
    x, y = 1, 1
    for j in range(120):
        assert x*x-3*y*y == -2
        assert y % 5 == (1,3,1)[j % 3]
        assert (y % 3 == 0) == (j % 3 == 1)
        x, y = 2*x+3*y, x+2*y


def check_tower():
    """Local arithmetic for the strengthened prime-power bound, including small bases."""
    for q,l in ((5,11),(7,13),(11,23)):
        X = nmod_poly([0,1],l)
        phi = nmod_poly([1]*q,l)
        h = nmod_poly([],l)
        hits = []
        for t in range(1,l):
            h += X**t * pow(t,-1,l)
            d = h.gcd(phi)
            if d.degree() >= 2:
                hits.append((t, sorted(int(r) for r,_ in d.roots())))
                assert d.degree() == 2
        assert hits == ([(9,[3,9])] if l == 11 else [])
        print("small pairs", q, l, hits)
    assert Z((1-3)*(1-9)).jacobi(11) == 1
    count = 0
    for q in primes(500):
        if q == 2:
            continue
        m = q
        for a in range(1,9):
            n = m*m
            if m >= 7 and (q != 3 or m > 9):
                count += 1
                T = (6*n+1)*(16*n+1)
                assert T < 97*n*n
                assert (2*n+1)**3 > T and 25*(2*n-1)**2 > T
                for i in range(1,2*a):
                    u = q**i
                    D = n//u
                    # Test the two elementary estimates before substituting D.
                    if u <= 81:
                        assert 9*(2*D+1)**((u+1)//2) >= 4*n*n
                        assert (8*D+1)**((u+1)//2)*(19 if q == 3 else 1) > T
                if q == 3:
                    assert 19*(2*n+1)*(10*n+1) > T
                    assert 19*(8*n+1)*(2*n+1) > T
                else:
                    assert (4*n+1)*(28*n+1) > T
                    assert (6*n+1)*(22*n+1) > T
                    assert (24*n+1)*(4*n+1) > T
                    if q != 5:
                        assert (4*n+1)*(16*n+1) % 5 == 0
                    elif a % 2 == 0:
                        u = 5**(a//2)
                        assert (2*m+1-2*u)*(2*m+1+2*u) == 4*n+1
                    else:
                        l = 4*n+1
                        alpha = (1+2*m)*pow(2,-1,l) % l
                        assert alpha*alpha % l == m and Z(alpha).jacobi(l) == 1
            m *= q
    print("tower inequalities", count)
    for a in (2,3,4):
        n = 3**(2*a)
        M = 1 << (n.bit_length()-1)
        if 3*M < 2*n and 4*n < 7*M:
            # The normalized polynomial M F_n in (Z/8)[X] with odd denominators inverted.
            for d in (3,9):
                coeff = [0]*d
                for j in range(1,7):
                    coeff[j*(M//4)%d] += 4//gcd(4,j)*pow(j//gcd(4,j),-1,8)
                assert Poly.cyclotomic(d).resultant(Poly(coeff)) % 8 == 5
                print("mod 8", n, d, 5)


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
        print("common-site bound", (6*n+1)*(16*n+1))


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
    check_jacobi()
    check_tower()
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
