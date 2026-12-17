"""Finite checks for the two prescribed characters. Requires python-flint."""

from functools import lru_cache
from math import gcd, isqrt
import sys

from flint import nmod_poly

D = 3**16
P = 2*D+1
Q = 4*(D//3)+1
T = 922180993
N = 5*P-1


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n)+1))


def digit(r):
    b = N
    while b >= r:
        b //= r
    return b


def order(r, mod, val):
    assert pow(r, val, mod) == 1
    residual = val
    for l in (2, 3):
        if val % l == 0:
            assert pow(r, val//l, mod) != 1
        while residual % l == 0:
            residual //= l
    assert residual == 1


def exceptions():
    assert all(prime(r) for r in (P, Q, T, 2401513))
    assert 6*2**26 < N and N+1 < 7*2**26
    assert N == 430467214 and digit(P) == 4 and digit(Q) == 7
    # For r = c*3^v +/- 1 with ord_D(r) < b, r*ord_D(r) < N,
    # r >= (2/3)*c*3^v and ord_D(r) >= D/3^v.
    assert 3*N < 2*D*16 and 3**19 > N+1
    a = {}
    for v in range(1, 19):
        for c in range(1, 16):
            if c % 3 == 0:
                continue
            for eps, delta in ((1, 1), (-1, 2)):
                r = c*3**v + eps
                if r > N or not prime(r):
                    continue
                t = delta*3**max(0, 16-v)
                order(r, D, t)
                if t < digit(r):
                    a[r] = t
    assert a == {52489: 6561, 39367: 2187, 472393: 729, 1062881: 162,
                 19131877: 9, Q: 3, 57395627: 6, P: 1}
    # For ord_T(r)<b the order divides 384, since b <= sqrt(N).
    assert T-1 == 384*2401513 and 2401513**2 > N and T > N
    g = 177195039
    order(g, T, 384)
    b = {}
    for i in range(384):
        r = pow(g, i, T)
        if r > N or not prime(r):
            continue
        t = 384//gcd(i, 384)
        order(r, T, t)
        if t < digit(r):
            b[r] = t
    assert b == {Q: 3, 1537751: 24}
    print("exceptional orders at D and T:", a, b)
    assert a.pop(P) == 1 and a.pop(Q) == b.pop(Q) == 3
    assert not a.keys() & b.keys()
    return a | b


def poly(r):
    b = digit(r)
    f = nmod_poly([b*pow(i, -1, r) % r for i in range(1, b+1)], r)
    assert f.degree() == b-1 and f[b-1] == 1
    return f


def skip(r, t):
    """A gcd divisibility proof for each forbidden factor degree."""
    f = poly(r)
    X = nmod_poly([0, 1], r)

    @lru_cache(None)
    def frob(n):
        if n == 1:
            return pow(X, r, f)
        if n % 3 == 0:
            a = frob(n//3)
            return a.compose_mod(a, f).compose_mod(a, f)
        a = frob(n//2)
        b = a.compose_mod(a, f)
        return b if n % 2 == 0 else b.compose_mod(frob(1), f)

    results = []
    for j in range(t, f.degree()+1, t):
        k = j//(2 if t in (6, 24) else 3)
        assert 0 < k < j and j % k == 0
        g = f.gcd(frob(j)-X)
        assert (frob(k)-X) % g == 0
        results.append((j, k, g.degree()))
    frob.cache_clear()
    if "--factor" in sys.argv:
        lead, factors = f.factor()
        recon = nmod_poly([int(lead)], r)
        for a, exponent in factors:
            recon *= a**exponent
            assert a.degree() % t != 0
        assert recon == f
        print("factor degrees:", r, sorted(a.degree() for a, _ in factors), flush=True)
    print("prime, leading digit, (excluded, earlier, gcd degree):", r, digit(r), results,
          flush=True)
    return len(results)


def geom_value(r, e, u, w):
    """Resultant against the geometric polynomial for exponent s^e.

    s is 1 modulo the part of r^k-1 away from D and T, 1+u*D/3
    modulo D, and w modulo T. The polynomial is monic with f(1) != 0.
    """
    f = poly(r)
    X = nmod_poly([0, 1], r)
    k = 1 if r == P else 3
    F = r**k-1
    M = F//D
    if r == Q:
        assert M % T == 0
        M //= T
    assert gcd(M, D*T) == 1 and (M*D*(1 if r == P else T) == F)
    assert pow(X, r**k, f) == X and f(1) != 0
    L = F//D
    s = 1+L*((u*(D//3)*pow(L,-1,D)) % D)
    if r == Q:
        L = F//T
        s += L*((w-s)*pow(L,-1,T) % T)
    assert s % M == 1 % M and s % D == 1+u*(D//3)
    assert (r == P or s % T == w) and gcd(s, F) == 1
    top = int(f.resultant(pow(X, pow(s,e,F), f)-1))
    bottom = int(f.resultant(X-1))
    value = top*pow(bottom, -1, r) % r
    assert value
    return value


def sign_pair(r, u, w):
    values = [geom_value(r, e, u, w) for e in (1, 2)]
    signs = "".join("+" if pow(v, r//2, r) == 1 else "-" for v in values)
    return signs, values


def profiles():
    table = ((1, 4, 8, 12), (2, 3, 1, 5), (7, 1, 2, 8))
    for u, row in enumerate(table):
        sp, vp = sign_pair(P, u, 1)
        assert sp == ("++", "+-", "-+")[u]
        for w, pattern in zip(row, ("++", "+-", "-+", "--"), strict=True):
            sq, vq = sign_pair(Q, u, w)
            assert sq == pattern
            print("u, w, signs and values at P and Q:", u, w, sp, vp, sq, vq)


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    remaining = exceptions()
    profiles()
    count = sum(skip(r, remaining[r]) for r in sorted(remaining, reverse=True))
    print("excluded degrees:", count)
    assert count == 22


if __name__ == "__main__":
    main()
