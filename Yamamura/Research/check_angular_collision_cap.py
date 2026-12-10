"""Factorization-free inert-sector collision cut at actual n=327²."""
from argparse import ArgumentParser
from math import prod

from flint import fmpz, fmpz_poly, nmod_poly
from sympy import isprime, primerange

N = 327**2
Q = 109
KNOWN = (136033, 190097, 1069291)  # #508's disjoint witnesses


def phi(d):
    coefficients = [0] * (2*d//3 + 1)
    coefficients[0] = coefficients[d//3] = coefficients[-1] = 1
    return coefficients


def norms():
    L = fmpz(1)
    for j in range(2, N+1):
        L = L.lcm(j)
    A = [L] + [fmpz(0) for _ in range(8)]
    for j in range(1, N+1):
        A[j % 9] += L//j
    R = {}
    for d in (3, 9):
        B = [fmpz(0) for _ in range(d)]
        for i, c in enumerate(A):
            B[i % d] += c
        R[d] = abs(fmpz_poly(phi(d)).resultant(fmpz_poly(B)))
    return R, L


def modular_controls(R, L):
    for p in KNOWN:
        assert isprime(p) and p > N and pow(p, 54, Q) == 1
        B = [1] + [0] * 8
        for j in range(1, N+1):
            B[j % 9] = (B[j % 9] + pow(j, -1, p)) % p
        for d in (3, 9):
            C = [0]*d
            for i, c in enumerate(B):
                C[i % d] = (C[i % d] + c*int(L % p)) % p
            assert int(nmod_poly(phi(d),p).resultant(nmod_poly(C,p))) == int(R[d] % p)


def check(ceiling):
    Q2 = 1 << (N.bit_length() - 1)
    assert 6*Q2 <= 4*N < 7*Q2 and isprime(Q) and N == 9*Q*Q
    R, L = norms()
    modular_controls(R, L)
    assert (R[3] % Q, R[9] % Q) == (58, 69)
    # Verify every small factor at once: the support of L is exactly p <= N.
    assert R[3].gcd(L) == 13*19 and R[9].gcd(L) == 1
    upper = [R[3]//(13*19), R[9]]
    assert all(u.gcd(L) == 1 for u in upper)
    assert upper[0].gcd(upper[1]) == 1
    assert [x.bit_length() for x in upper] == [308664, 926018]
    assert [int(x % Q) for x in upper] == [2, 69]
    assert [pow(int(x % Q), 54, Q) for x in upper] == [108, 108]

    signs = {r for r in range(1, Q) if pow(r,54,Q)==Q-1}
    batch, count = [], 0

    def block():
        P = prod(batch)
        for u in upper:
            assert u.gcd(P) == 1, ("prime hit", u.gcd(P))
        batch.clear()

    for p in primerange(N+1, ceiling+1):
        # For d=3,9 and p>N, the residue degree is odd iff p=1 mod 3.
        if p % 3 == 1 and p % Q in signs:
            batch.append(p)
            count += 1
            if len(batch) == 4096:
                block()
    if batch:
        block()
    print(f"PASS n={N}: 2 disjoint negative sectors, {count} eligible primes excluded through {ceiling}")


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--ceiling", type=int, default=100000000)
    check(cli.parse_args().ceiling)
