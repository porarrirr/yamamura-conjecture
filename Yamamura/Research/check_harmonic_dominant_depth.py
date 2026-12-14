"""Exact small controls for harmonic-dominant-depth.md. Python standard library."""
from fractions import Fraction
from math import comb, isqrt, lcm, prod
import platform

from check_harmonic_repeated_depth import data, mul, primitive_lift, valuation, value


def trace_check(q):
    n, d = q*q, q*(q-1)
    A, _ = data(q)

    def ram(k):
        return n*int(k % n == 0) - q*int(k % q == 0)

    # Newton sums of A, without choosing embeddings.
    powers = [Fraction(n)]
    for k in range(1, 2*n-1):
        c = k*A[n-k] if k <= n else 0
        powers.append(-(Fraction(c)+sum(A[n-i]*powers[k-i]
                                        for i in range(1, min(n+1, k))))/A[n])

    scale = lcm(*(v.denominator for v in powers))
    powers = [int(v*scale) for v in powers]
    # Columns T(zeta^s) in the theta basis.
    columns = [[sum(A[i]*ram(s+i-j-1) for i in range(j+1, n+1))
                for j in range(n)] for s in range(d)]
    pair = mul(A, [i*(i-1)*A[i] for i in range(2, n+1)])
    expected = [-sum(a*ram(t+j) for j, a in enumerate(pair)) for t in range(2*d-1)]
    for s, f in enumerate(columns):
        assert not sum(a*b for a, b in zip(f, powers))
        row = [sum(a*powers[i+j] for i, a in enumerate(f)) for j in range(n)]
        for t, g in enumerate(columns):
            assert sum(a*b for a, b in zip(row, g)) == expected[s+t]*scale
            assert expected[s+t] % A[0] == 0
    print("trace", q, d*d)


def jet(f, x, j, m):
    return sum(c*comb(i, j)*pow(x, i-j, m) for i, c in enumerate(f) if i >= j) % m


def model(q):
    A, phi = data(q)
    n, d = q*q, q*(q-1)
    L = A[0]
    E = [q*(s+d//2) for s in range(q)]
    band = [p for p in range(2, n+1) if all(p % i for i in range(2, isqrt(p)+1))
            and any(n < 2*p**j <= 2*n for j in range(1, n.bit_length()+1))]
    M = d*prod(E[1:])*prod(band)
    p = next(a for a in range(n**4+n+1, 2*n**4, 2*n)
             if all(a % j for j in range(2, isqrt(a)+1)))
    r, k, m = 8, 3, min(n//4, (d-3*q-1)//2)
    cap = r+1
    P, K = p**cap, p**k
    g = primitive_lift(q, p, cap)
    roots = [pow(g, j, P) for j in range(1, n)]
    y = roots[0]
    low = roots[q-1::q]

    def moment(h, s):
        return sum(i*h[i] for i in range(s, len(h), q))

    def verify(W, z, depth, local):
        # W is the change in the upper power-basis representative.
        assert len(W) == d and all(v % M == 0 for v in W)
        for mode in ("D", "T"):
            c = [-W[0]]
            for s in range(1, q):
                if mode == "D":
                    a, b = moment(W, 0)+E[0]*c[0]-moment(W, s), E[s]
                else:
                    a, b = d*c[0]+s*W[s], d
                assert a % b == 0 and (a//b) % prod(band) == 0
                c.append(a//b)
            B = [a+b+c for a, b, c in zip(A, W+[0]*(q+1), mul(phi, c)+[0])]
            assert B[0] == L and B[n] == L//n
            long_primes = [ell for ell in band if 2*ell > n]
            assert len(long_primes) >= 2
            for ell in long_primes:
                assert valuation(B[0], ell, 2) == valuation(B[n], ell, 2) == 1
                assert [i for i, a in enumerate(B) if a % ell] == [ell]
            if mode == "D":
                assert len({moment(B, s) for s in range(q)}) == 1
            else:
                diff = [a-b for a, b in zip(B, A)]
                assert len({(q-1)*(sum(diff[s::q])-sum(W[s::q]))-s*W[s]
                            for s in range(q)}) == 1
            assert all(valuation(value(B, x, P), p, cap) ==
                       (depth if x == y else 1 if x == z else 0) for x in roots)
            for x in (y, z):
                if local:
                    assert all(jet(B, x, j, K) == jet(A, x, j, K) for j in range(1, m+1))
                else:
                    assert jet(B, x, 1, p) != 0

    for z in (roots[1], low[0]):
        # Hermite interpolation of W mod p^k by successive linear factors.
        f, basis = [0]*d, [0]*q+[1]
        for x in [y]+([z] if z not in low else [])+low:
            target = (0 if x == y else p if x == z else 1)-value(A, x, K)
            for j in range(m+1 if x in (y, z) else 2):
                t = ((target if not j else 0)-jet(f, x, j, K))*pow(jet(basis, x, j, K), -1, K) % K
                for i, a in enumerate(basis):
                    f[i] = (f[i]+t*a) % K
                basis = [a % K for a in mul(basis, [-x, 1])]
        assert len(basis) <= d
        # Add a multiple avoiding any extra upper zeros.
        forbidden = set()
        for x in roots:
            if x not in low and x not in (y, z):
                forbidden.add(-(value(A, x, p)+value(f, x, p))*pow(value(basis, x, p), -1, p) % p)
        t = next(i for i in range(n) if i not in forbidden)
        for i, a in enumerate(basis):
            f[i] = (f[i]+t*a) % K
        W = [M*(a*pow(M, -1, K) % K) for a in f]
        err = (p**r-value(A, y, P)-value(W, y, P)) % P
        assert err % K == 0
        W[0] += M*K*((err//K)*pow(M, -1, P//K) % (P//K))
        verify(W, z, r, True)

    z = roots[1]
    # Independent simultaneous (2,1) CRT control, using only two coordinates.
    target = [(a-value(A, x, p**3))*pow(M, -1, p**3) % (p**3)
              for x, a in [(y, p*p), (z, p)]]
    slope = (target[0]-target[1])*pow(y-z, -1, p**3) % (p**3)
    W = [M*((target[0]-slope*y) % (p**3)), M*slope]+[0]*(d-2)
    verify(W, z, 2, False)
    print("model", q, p, "jet", m, "mod p^", k)


if __name__ == "__main__":
    print(platform.python_version())
    for prime in [3, 5, 7, 11]:
        trace_check(prime)
    for prime in [7, 11, 13]:
        model(prime)
