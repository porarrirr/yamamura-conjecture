"""Exact 953² lower-only real cyclotomic unit mark, and odd-period filter."""
from math import gcd
from flint import nmod_poly
from sympy import isprime, primerange

Q, P, N, M = 953, 1907, 953**2, 476
X = nmod_poly([0, 1], 2)
PHI = ((X**119 + 1) * (X + 1)) // ((X**17 + 1) * (X**7 + 1))
DIF = (X**136 + 1) * (X**56 + 1)
CYC = X**M + 1


def bits(seq):
    return sum(bit << i for i, bit in enumerate(seq))


def chi(x):
    assert x % P
    return int(pow(x, (P-1)//2, P) == P-1)


def low_support():
    hits = []
    checks = 0
    for p in primerange(3, N+1):
        if p % Q != 1:
            continue
        power = p
        while power*p <= N:
            power *= p
        b = N//power
        if b == 1:  # the short harmonic polynomial is X
            continue
        x = nmod_poly([0, 1], p)
        h = nmod_poly([pow(k, -1, p) for k in range(1, b+1)], p)
        r = h.gcd(x.pow_mod(N, h)-1)
        if r(1) == 0:
            r //= x-1
        if r.degree():
            hits.append((p, [int(c) for c in r.coeffs()]))
        checks += 1
    assert checks == 39
    assert hits == [(P, [1461*1094 % P, -(1461+1094) % P, 1])]
    print("exact split support below degree:", hits, "checks", checks)


def anchor():
    assert all(map(isprime, (P, Q)))
    assert P % Q == 1 and P % (Q*Q) != 1 and N//P == 476 < Q
    assert pow(1461, Q, P) == 1 and 1461 != 1
    assert all(pow(3, (Q-1)//d, Q) != 1 for d in (2, 7, 17))
    assert pow(3, M, Q) == Q-1
    assert pow(1461, pow(3, 805, Q), P) == 1094
    for root, digit in [(1461, 551), (1094, 404)]:
        p2 = P*P
        lift = pow(root, P, p2)
        assert pow(lift, Q, p2) == 1
        x, value = 1, P
        for j in range(1, N+1):
            x = x*lift % p2
            if j % P:
                value += P*pow(j, -1, p2)*x
            else:
                value += pow(j//P, -1, p2)*x
        assert value % p2 == digit*P
    u = []
    for i in range(M):
        x = pow(1461, pow(3, i, Q), P)
        u.append(chi(1+x))
        # Include the mod-q half-power in the real unit and check inversion.
        r = (1+x)*pow(x, -(Q+1)//2, P) % P
        z = pow(x, -1, P)
        assert r == (1+z)*pow(z, -(Q+1)//2, P) % P
        assert chi(r) == u[-1] == chi(1+z)
    v = [0, 805 % M]
    raw = [u[k] ^ u[(k+v[1]) % M] for k in range(M)]
    w = (DIF*nmod_poly(raw, 2)) % CYC
    # Multiplication shifts to k-136,k-56, not k+136,k+56.
    # Independently compute both conventions and check each permutation.
    alt = [raw[k] ^ raw[(k+136)%M] ^ raw[(k+56)%M] ^
           raw[(k+192)%M] for k in range(M)]
    assert bits(alt) == int(
        "bb8422d6ebadcae566935798482b1b4c7e5002f60131322a74fa4e39a01e21509ca0700f"
        "fdcd7736689f4b8d5bc34a5e7ccbddee8a76ab68eaf9bee", 16)
    assert [int(w[i]) for i in range(M)] == [alt[(k-192)%M] for k in range(M)]
    assert sum(alt) == 244 and gcd(v[1], M) == 7 and PHI.degree() == 96
    assert w.gcd(PHI**4) == 1
    print("real lower unit word: weight", sum(alt), "coprime to primitive quotient")


def guard_filter():
    # Kernel of DIF is exactly multiples of PHI^4; it is the sum
    # of periods 68 and 28, or 4 independent 7-by-17 row/column codes.
    assert CYC.gcd(DIF)*PHI**4 == CYC
    assert CYC.gcd(DIF).degree() == 92 == (7+17-1)*4
    for per in [68, 28]:
        for j in range(per):
            v = nmod_poly([int(i % per == j) for i in range(M)], 2)
            assert (DIF*v) % CYC == 0
    for a in range(8):
        for b in range(18):
            weight = a*(17-b)+(7-a)*b
            if weight:
                assert weight >= 7
                if weight == 7:
                    assert (a,b) in {(0,1),(7,16)}
    print("exact filter kernel, minimum nonzero weight 7, equality line shapes")


if __name__ == "__main__":
    low_support()
    anchor()
    guard_filter()
