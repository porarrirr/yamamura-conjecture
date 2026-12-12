#!/usr/bin/env python3
"""Replay the actual conductor-79 companion and optional all-interval screens."""

from argparse import ArgumentParser
from math import isqrt, prod
from resource import getrusage, RUSAGE_SELF
from time import perf_counter

from flint import fmpz, fmpz_mod_ctx, fmpz_mod_poly_ctx, fmpz_poly, nmod_poly
from sympy import primerange


N, D, ANCHOR = 237**2, 79, 1423
P, ROOT, LIFT, DIGIT = 1324158817, 216181932, 1630509226772812793, 408145211
SHIFTS = (1, 78, 23, 56, 8, 71, 26, 53)
CUTOFF = 100_000_000_000


def top_power(n, p):
    a = p
    while a*p <= n:
        a *= p
    return a


def divided_digit(p, root):
    modulus = p*p
    lift = pow(root, p, modulus)
    assert lift % p == root and pow(lift, N, modulus) == 1
    q = top_power(N, p) if p <= N else 1
    power, value = 1, q
    for j in range(1, N+1):
        power = power*lift % modulus
        b = j
        coefficient = q
        while b % p == 0:
            b //= p
            coefficient //= p
        value = (value + coefficient*power*pow(b, -1, modulus)) % modulus
    assert value and value % p == 0
    return lift, value//p


def character(a, p):
    assert a % p
    return int(pow(a, (p-1)//2, p) == p-1)


def self_word(p, root, digit, poly):
    units = {j: digit if j == 1 else int(poly(pow(root, j, p)))
             for j in range(1, D)}
    u = {j: character(a, p) for j, a in units.items()}
    return {j: (int(j == 1 and p % 4 == 3) + u[j] + u[pow(j, -1, D)]) % 2
            for j in u}


def raw_row(word, g):
    return tuple(word[g*j % D] for j in SHIFTS)


def full_witness(p, root, lift, digit):
    assert p > N and p % D == 1
    assert all(p % q for q in primerange(2, isqrt(p)+1))
    X = nmod_poly([0, 1], p)
    inv = [0, 1]
    for j in range(2, N+1):
        inv.append(-(p//j)*inv[p%j] % p)
    F = nmod_poly([1]+inv[1:], p)
    # F has degree N and leading coefficient 1/N. This is (X^N-1) mod F.
    rem = -1-N*(F-X**N*inv[N])
    C = F.gcd(rem)
    if C(1) == 0:
        C //= X-1
    assert C == X-root
    assert root != 1 and pow(root, D, p) == 1
    assert divided_digit(p, root) == (lift, digit)
    return self_word(p, root, digit, F)


def anchor():
    p, r = ANCHOR, 1054
    d = divided_digit(p, r)[1]
    assert d == 243 and pow(r, D, p) == 1 and r != 1
    H = nmod_poly([0]+[pow(j,-1,p) for j in range(1, N//p+1)], p)
    X = nmod_poly([0,1], p)
    assert H.gcd(nmod_poly([1]*D, p)) == X-r
    return self_word(p,r,d,H)


def below():
    contacts, count = [], 0
    for p in primerange(3,N+1):
        if p % D != 1:
            continue
        count += 1
        H = nmod_poly([0]+[pow(j,-1,p) for j in range(1,N//top_power(N,p)+1)],p)
        g = H.gcd(nmod_poly([1]*D,p))
        if g.degree() > 0:
            contacts.append((p,g.degree()))
    assert count == 80 and contacts == [(ANCHOR,1)]
    # The sole ramified conductor-79 local value is a unit, as is the dyadic one.
    assert N//top_power(N,D)==9 and sum(pow(j,-1,D) for j in range(1,10))%D==47


def coefficients():
    L = fmpz(prod(top_power(N,p) for p in primerange(2,N+1)))
    A = [fmpz(0)]*D
    A[0] = L
    for j in range(1,N+1):
        A[j%D] += L//j
    return L,A


def norm(A):
    W = fmpz_poly([1]*D).resultant(fmpz_poly(A))
    assert W.bit_length()==6_318_863 and W > 0 and W % 2 == 1
    assert W % ANCHOR == W % P == 0
    return W


def sieve(lo, hi, small):
    """All primes congruent to 1 modulo D in [lo, hi), via progression sieve."""
    start = lo+(1-lo)%D
    size = (hi-start+D-1)//D
    flags = bytearray(b'\1')*size
    for p in small:
        if p == D:
            continue
        j = max(0,(p*p-start+D-1)//D)
        j += (-start*pow(D,-1,p)-j)%p
        if j < size:
            flags[j::p] = bytes((size-1-j)//p+1)
    return [start+i*D for i,v in enumerate(flags) if v and start+i*D >= 2]


def product_tree(xs):
    if len(xs) <= 32:
        return fmpz(prod(xs))
    k = len(xs)//2
    return product_tree(xs[:k])*product_tree(xs[k:])


def screen(W, cap):
    start = N+1
    small = list(primerange(2,isqrt(cap)+1))
    hits, count = [], 0
    for lo in range(start,cap+1,500_000_000):
        hi = min(cap+1,lo+500_000_000)
        ps = sieve(lo, hi, small)
        count += len(ps)
        g = W.gcd(product_tree(ps))
        if g != 1:
            hits.extend(p for p in ps if g%p == 0)
    return count,hits


def trace_numerators(L,A,W):
    """Recover W Tr(1/A) and W Tr(X/A) by the same inverse lift."""
    bound = (D-1)*(L*(1+N.bit_length()))**(D-2)
    target = (2*bound).bit_length()
    B = [0]*D
    B[-(1<<(N.bit_length()-1))%D] = 1
    k = 1
    while k < target:
        k = min(2*k,target)
        ctx = fmpz_mod_poly_ctx(fmpz(1)<<k)
        X = ctx([0,1])
        rel = X**D-1
        old = ctx(B)
        error = 1-ctx(A).mul_mod(old,rel)
        if k == target:
            def trace_numerator(j):
                coefficient = int(old[j]+sum(old[(j-i)%D]*error[i] for i in range(D)))
                total = int(old(1)*(1+error(1)))
                z = (W*fmpz(D*coefficient-total)) % (fmpz(1)<<k)
                if z >= fmpz(1)<<(k-1):
                    z -= fmpz(1)<<k
                assert abs(z) <= bound
                return fmpz(z)
            return trace_numerator(0),trace_numerator(D-1)
        B = [int(c) for c in old+old.mul_mod(error,rel)]
    raise AssertionError("missing final precision")


def cross_gcd(W, L, d):
    X = fmpz_poly([0,1])
    phi3 = X**2+X+1
    phi = {3:phi3, 9:X**6+X**3+1,
           237:(X**158+X**79+1)//phi3}[d]
    folded = [fmpz(0)]*d
    folded[0] = L
    for j in range(1,N+1):
        folded[j%d] += L//j
    return W.gcd(phi.resultant(fmpz_poly(folded)%phi))


def main():
    start = perf_counter()
    cli = ArgumentParser()
    cli.add_argument("--screen", action="store_true")
    cli.add_argument("--collision", action="store_true")
    cli.add_argument("--cross-237", action="store_true", help="slower degree-156 exact norm")
    args = cli.parse_args()
    m = 1<<(N.bit_length()-1)
    assert 6*m <= 4*N < 7*m
    below()
    a,b = anchor(),full_witness(P,ROOT,LIFT,DIGIT)
    assert raw_row(a,1)==(1,0,0,1,0,0,0,1)
    assert raw_row(b,1)==(0,0,1,0,1,1,1,1)
    assert raw_row(a,5)==(1,0,1,1,0,1,1,0)
    assert raw_row(b,5)==(0,0,0,1,1,1,0,1)
    assert sum(raw_row(a,5)+raw_row(b,5))%2==1
    print("full valuation-one witness verified",P,ROOT,DIGIT,flush=True)
    if args.screen or args.collision or args.cross_237:
        L,A = coefficients()
        W = norm(A)
    if args.screen:
        count,hits = screen(W,CUTOFF)
        assert count == 52_791_745 and hits == [P]
        print("split primes through cutoff",CUTOFF,count,hits,flush=True)
    if args.collision:
        j,jx = trace_numerators(L,A,W)
        g = W.gcd(j)
        assert g == 1
        residues = fmpz_mod_ctx(W)
        R = residues(jx)/residues(j)
        r = int(R)
        assert r%ANCHOR == 1054 and r%P == ROOT
        assert R**D == 1 and W.gcd(fmpz(r-1)) == 1
        # Reduction of fmpz modular arithmetic evaluates the full folded value.
        cx = fmpz_mod_poly_ctx(W)
        assert cx(A)(r) == 0
        quotient = W//(ANCHOR*P)
        assert W == quotient*ANCHOR*P and quotient.gcd(fmpz(ANCHOR*P)) == 1
        assert not quotient.is_square()
        assert cross_gcd(W,L,3) == cross_gcd(W,L,9) == 1
        print("conductor collision gcd",g,"; residual exact nonsquare and small cross gcds checked",flush=True)
    if args.cross_237:
        assert cross_gcd(W,L,237) == 1
        print("conductor-237 cross gcd 1",flush=True)
    print("seconds",round(perf_counter()-start,2),"peak KiB",getrusage(RUSAGE_SELF).ru_maxrss)


if __name__ == "__main__":
    main()
