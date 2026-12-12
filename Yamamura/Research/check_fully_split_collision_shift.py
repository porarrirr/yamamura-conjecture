#!/usr/bin/env python3
"""Complete collision screen for a derivative-preserving, non-actual shift."""
from math import gcd, lcm
from time import monotonic

from sympy import Matrix, Poly, Symbol
from sympy.ntheory.modular import crt

from check_collision_residual_frobenius import check, contact_data, char

X = Symbol("X")


def pencil(n,L):
    # Characteristic polynomial of minus the original L F on Z[X]/S_n.
    coeff = [L] + [L//j for j in range(1,n+1)]
    coeff[0] += coeff.pop()
    tail = coeff.pop()
    a = [tail - x for x in coeff]
    rows = []
    for _ in a:
        rows.append(a)
        a = [-a[-1]]+[u-a[-1] for u in a[:-1]]
    return Poly.from_list(list(map(int,Matrix(rows).charpoly().all_coeffs())),X)


def horner(poly,shift,modulus):
    u = 0
    for v in poly.all_coeffs():
        u = (u*shift+int(v))%modulus
    return u


if __name__ == "__main__":
    t0 = monotonic()
    n, p, other, q = 25, 151, 31, 4572551
    assert p % n == 1
    L = lcm(*range(1,n+1))
    P = pencil(n,L)
    W,J = int(P.eval(0)),int(P.diff().eval(0))
    assert gcd(W,J) == 31
    delta = abs(int(P.discriminant()))
    assert delta > 0
    core = delta
    for r in (2,p,other):
        while core % r == 0:
            core //= r
    mod = lcm(8*core,q*q)
    # Choose any constant avoiding even a single contact at 31.
    G = Poly.from_list([1]*n,X,modulus=other)
    B = Poly.from_list([L//j for j in range(n,0,-1)]+[0],X,modulus=other)
    c31 = next(c for c in range(other) if G.gcd(B+L*c).degree() == 0)
    c,period = map(int,crt([mod,other,p*p],[1,c31,64],check=True))
    assert c > 1 and c%8 == 1 and c%(p*p) == 64 and c%(q*q) == 1
    shift = L*(c-1)
    # At tame primes, a corank-two zero is a repeated critical value,
    # so the complete possible support is contained in delta.
    C = gcd(delta,horner(P,shift,delta),horner(P.diff(),shift,delta))
    assert C % p == 0
    r = C
    while r%p == 0:
        r//=p
    assert r == 1
    # At the only degree prime 5, reduction of L F_c is a monomial.
    assert L%5 == 0 and (L//n)%5
    depths, eps = check(n,p,64,"fully level-split derivative-preserving shift")
    assert depths == [(1,1),(1,1)]
    assert eps[0] == (2,20,-1) and eps[1] == (2,47,1)
    assert char(20,p) == char(47,p) == 1
    *_,d = contact_data(n,q,1)
    assert d == [(1,1)]  # Isolated odd valuation by the separate CRT congruence.
    print(f"all odd collision support is {{{p}}}; exact gcd {C}; "
          f"shift representative {c.bit_length()} bits; period {period.bit_length()} bits; "
          f"universal collision discriminant {delta.bit_length()} bits")
    print(f"preserves actual singleton at {q}; replay {monotonic()-t0:.2f}s")
