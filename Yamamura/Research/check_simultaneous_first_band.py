#!/usr/bin/env python3
"""Exact arithmetic for a structural no-go theorem, not a degree or prime sweep."""
from math import isqrt, prod


def first_root_in_class(M, a, m):
    # Integer left endpoint for s^2 >= 3M/2, then move into the class.
    lo = 1 + isqrt((3*M-1)//2)
    s = lo + (a-lo)%m
    assert 3*M <= 2*s*s and 4*s*s < 7*M
    return s


def check_block(k, powers):
    M = 1<<k
    for p,e in powers:
        Q = p**e
        assert e > 0 and 7*Q <= 8*M and 7*M <= 8*Q
    # Concentration in any fixed root progression is compatible with the band.
    m = 2*prod(p for p,_ in powers)
    for r in (1,-1):
        s = first_root_in_class(M,r,m)
        n = s*s
        assert s%2 and s%m==r%m
        for p,e in powers:
            assert p**e <= n < 2*p**e
    return n.bit_length()


def normalized(n,p,r):
    h = 0
    while p**(h+1) <= n:
        h += 1
    modulus = p**r
    out = [p**h%modulus]
    for j in range(1,n+1):
        b, t = j, 0
        while b%p == 0:
            b //= p
            t += 1
        out.append((p**(h-t)*pow(b,-1,modulus))%modulus)
    return out,p**h


def sylvester_mod(f,g,m):
    # Descending order, f rows first; use unit pivots, even for modulus 8.
    d,e = len(f)-1,len(g)-1
    S = [[0]*i+f[::-1]+[0]*(e-1-i) for i in range(e)]
    S += [[0]*i+g[::-1]+[0]*(d-1-i) for i in range(d)]
    det = 1
    for j in range(d+e):
        i = next(i for i in range(j,d+e) if S[i][j]%m and
                 (S[i][j]%2 if m==8 else True))
        if i!=j:
            S[i],S[j] = S[j],S[i]
            det = -det
        a = S[j][j]
        det = det*a%m
        b = pow(a,-1,m)
        for i in range(j+1,d+e):
            t = S[i][j]*b%m
            if t:
                for k in range(j+1,d+e):
                    S[i][k] = (S[i][k]-t*S[j][k])%m
                S[i][j] = 0
    return det%m


def main():
    # The proof gives all n in each indicated block. Only fixed certificates
    # are replayed; the enormous polynomials are never constructed.
    data = (
        (30,((3,19),(5,13))),
        (309,((3,195),(5,133),(7,110))),
        (7386,((3,4660),(5,3181),(7,2631),(11,2135),(13,1996))),
    )
    for k,powers in data:
        assert check_block(k,powers)==k+1
        print(f"entire dyadic Q3 block at k={k}; odd probes {[p for p,_ in powers]}")
    for n,p in ((25,5),(49,3),(49,7)):
        f,Q = normalized(n,p,1)
        assert [i for i,a in enumerate(f) if a] == [Q] and f[Q]==1
        assert sylvester_mod([1]*n,f,p)==1
    for n in (25,49):
        assert sylvester_mod([1]*n,normalized(n,2,3)[0],8)==1
    print("three odd-place and two dyadic Sylvester controls passed")


if __name__ == "__main__":
    main()
