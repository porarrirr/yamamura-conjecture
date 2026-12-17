"""Exact checks for odd-contact-cost.md. CPython 3.12.16 and python-flint 0.9.0."""

from math import gcd, lcm, prod
from itertools import product
from flint import fmpq_poly as Q, fmpz as Z, fmpz_poly as Poly, nmod_poly


def coefficients(m):
    n = m * m
    assert 4 * n // (1 << (n.bit_length() - 1)) == 6
    L = Z(lcm(*range(1, n + 1)))
    return Poly([L // max(1, i) for i in range(n + 1)])


def radical(n):
    return prod(p for p in range(2, n + 1) if n % p == 0 and Z(p).is_prime())


def root_mod_norm(A, d, remove=1):
    """Verify a single root modulo the entire norm after primary exclusions."""
    phi = Poly.cyclotomic(d)
    a = A % phi
    norm = phi.resultant(a)
    assert norm > 1 and norm % 2 == 1
    D = norm
    while D.gcd(remove) > 1:
        D //= D.gcd(remove)
    g, u, _ = Q(a).xgcd(Q(phi))
    assert g == 1 and norm % u.denom() == 0
    B = u.numer() * (norm // u.denom())
    assert a * B % phi == norm
    k = phi.degree()
    assert D > 1 and B[k-1].gcd(D) == 1
    x = (B[k-2] * pow(B[k-1], -1, D) - phi[k-1]) % D
    # Check both congruences independently by Horner evaluation.
    for f in (phi, a):
        value = Z(0)
        for i in range(f.degree(), -1, -1):
            value = (value * x + f[i]) % D
        assert value == 0
    return norm, D, x


def check_groups(m):
    n = m * m
    A = coefficients(m)
    W = Z(1)
    groups = {}
    for d in range(2, n + 1):
        if n % d:
            continue
        norm, D, x = root_mod_norm(A, d, 31 if m == 5 else 1)
        assert W.gcd(norm) == 1 and norm.gcd(n) == 1
        W *= norm
        r = radical(d)
        groups.setdefault(r, []).append((d, D, pow(x, d//r, D)))
    if m == 5:
        # The omitted 31-part has two depth-one roots in the lower layer.
        lower = Poly.cyclotomic(5).resultant(A)
        assert lower % 31**2 == 0 and lower % 31**3 != 0
        assert W % 31**3 != 0
        assert nmod_poly(list(map(int, A.coeffs())), 31).gcd(
            nmod_poly([1]*25, 31)) == nmod_poly([8, -6, 1], 31)
    checks = 0
    for r, rows in groups.items():
        # The excess over a primary exclusion is a square here.
        assert prod(int(D % 8) for _, D, _ in rows) % 8 == 1
        symbols = {(d, t): (1 - pow(x, t, D)).jacobi(D)
                   for d, D, x in rows for t in range(1, r)}
        # Rotate each conductor in turn, allowing nonunit exponents a.
        for d, _, _ in rows:
            for b in range(1, r):
                if gcd(b, r) != 1:
                    continue
                for a in range(1, r):
                    sign = 1
                    for e, _, _ in rows:
                        t = a * (b if d == e else 1) % r
                        sign *= symbols[e, t]
                        if m == 5 and e == 5:
                            sign *= prod(Z(1-pow(z,t,31)).jacobi(31) for z in [2,4])
                    assert sign == -1
                    checks += 1
    print("m, bits(W), C, radicals, sign checks:", m, W.bit_length(),
          31 if m == 5 else 1, sorted(groups), checks)


def check_wild():
    # For 117^2 the centre is singular at 3. Determine the whole gcd
    # in characteristic 3, without building a large characteristic-zero norm.
    m = 117
    p = 3
    n = m*m
    e = 1
    while p*e <= n:
        e *= p
    g = nmod_poly([1]*n, p)
    top = [0]*(n+1)
    for j in range(1, n//e+1):
        top[e*j] = pow(j, -1, p)
    common = g.gcd(nmod_poly(top,p))
    assert common == nmod_poly([-1,1],p)**80
    assert 2*(1+1) <= 2*(common.degree()//2)
    print("wild", m, p, common.degree())


def signed_examples():
    # Finite-field controls. These are not asserted to be harmonic contacts.
    for r, p, x in [(3, 13, 3), (5, 101, 95), (15, 4861, 2447), (15, 12781, 1411), (21, 51913, 33091)]:
        labels = [pow(x,i,p) for i in range(r)]
        assert pow(x,r,p)==1 and len(set(labels))==r and Z(p).is_prime()
        signs = {int(Z((u-v)%p).jacobi(p)) for u in labels for v in labels if u!=v}
        assert len(signs) == 1
        c = next(a for a in range(2,p) if Z(a).jacobi(p)==-1)
        image = {(u-c*v)%p for u in labels for v in labels}
        assert 0 not in image and len(image) == r*r < p
        print("labels", r, p, signs.pop(), len(image))


def projected_examples():
    # In each product the two sign patterns are individually nonconstant.
    cases = [(3, [(73, 64)]), (5, [(31, 2), (71, 54)]),
             (7, [(71, 48), (127, 16)]), (9, [(37, 34), (109, 66)]),
             (15, [(211, 134), (331, 203)]), (21, [(547, 360), (1051, 843)])]
    for r, factors in cases:
        primes = [p for p, _ in factors]
        for p, x in factors:
            assert Z(p).is_prime() and pow(x, r, p) == 1
            assert len({pow(x, i, p) for i in range(r)}) == r
            if len(factors) > 1:
                assert len({Z(1-pow(x, i, p)).jacobi(p) for i in range(1, r)}) == 2
        labels = [tuple(e*pow(x, i, p) % p for p, x in factors)
                  for e, i in product((1, -1), range(r))]
        assert prod(primes) % 8 == 1 and len(set(labels)) == 2*r
        # u_0 = 1 is sent to infinity.
        v = [tuple(pow(y-1, -1, p) for p, y in zip(primes, w)) for w in labels[1:]]
        assert all(prod(Z(x-y).jacobi(p) for p, x, y in zip(primes, a, b)) == -1
                   for a in v for b in v if a != b)
        c = tuple(x-y for x, y in zip(v[0], v[1]))
        image = {tuple((x-t*y) % p for p, t, x, y in zip(primes, c, a, b))
                 for a in v for b in v}
        assert len(image) == (2*r-1)**2 <= prod(primes)
        print("projection", r, primes, len(image))


def eleven():
    roots = [z for z in range(2, 11) if pow(z, 5, 11) == 1]
    hits = {}
    for k in range(1, 11):
        hits[k] = [z for z in roots if sum(pow(z, i, 11) * pow(i, -1, 11)
                   for i in range(1, k+1)) % 11 == 0]
    assert {k: xs for k, xs in hits.items() if len(xs) >= 2} == {9: [3, 9]}
    assert prod(Z(1-z).jacobi(11) for z in hits[9]) == 1
    print("eleven", hits)


if __name__ == "__main__":
    for m in (5, 7, 21):
        check_groups(m)
    check_wild()
    signed_examples()
    projected_examples()
    eleven()
