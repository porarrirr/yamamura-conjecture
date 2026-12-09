#!/usr/bin/env python3
"""Exact adaptive local-square construction; requires SymPy."""
from functools import lru_cache
from math import isqrt, lcm
from sympy import Poly, symbols

X = symbols('X')


def primes(B):
    return [p for p in range(3, B+1, 2)
            if all(p % d for d in range(3, isqrt(p)+1, 2))]


def power_le(p, n):
    q = 1
    while q <= n // p:
        q *= p
    return q


@lru_cache(None)
def H(p, m):
    return Poly(sum(pow(j,-1,p)*X**j for j in range(1,m+1)), X, modulus=p)


@lru_cache(None)
def degrees(p,m):
    _, factors = H(p,m).factor_list()
    assert sum(f.degree()*a for f,a in factors) == m
    return tuple(f.degree() for f,a in factors)


def possible_digits(p,L,U):
    q = power_le(p,L)
    assert q >= p and L <= U < 2*L
    if U < p*q:
        return range(L//q,U//q+1)
    assert U < 2*p*q
    return tuple(range(L//q,p))+(1,)


def actual_residue(p,n,m):
    """Independent binary geometric sum mod H and Euclidean resultant."""
    h = H(p,m)
    one = Poly(1,X,modulus=p)
    zero = Poly(0,X,modulus=p)
    x = Poly(X,X,modulus=p).rem(h)
    a,b = one,zero
    for bit in bin(n)[2:]:
        b = (b*(one+a)).rem(h)
        a = (a*a).rem(h)
        if bit == '1':
            b = (b+a).rem(h)
            a = (a*x).rem(h)
    if b.is_zero:
        return 0
    # Res(G_n,H)=lc(H)^(n-1-deg b) Res(H,b), since n odd.
    return pow(int(h.LC()) % p,n-1-b.degree(),p)*int(h.resultant(b)) % p


def construction(B):
    ps = primes(B)
    W = B+sum(ps)
    full = lcm(8,*ps,*(p**j-1 for p in ps for j in range(1,p)))
    for k in range(12,4*full.bit_length()+32):
        Q=1<<k
        L=25*Q//16
        U=L+L//(16*B)
        if L < B:
            continue
        digit_sets=[possible_digits(p,L,U) for p in ps]
        assert all(len(ds)<=3 for ds in digit_sets)
        M=lcm(8,*ps,*(p**d-1 for p,ds in zip(ps,digit_sets)
                          for m in ds for d in degrees(p,m)))
        low=isqrt(L-1)+1
        s=1+((low-1+M-1)//M)*M
        n=s*s
        if n>U:
            continue
        assert n>B and n%8==1 and 3*Q<=2*n and 4*n<7*Q
        for p,ds in zip(ps,digit_sets):
            q=power_le(p,n)
            m=n//q
            assert m in ds and n%p==1
            assert all((n-1)%(p**d-1)==0 for d in degrees(p,m))
            residue=actual_residue(p,n,m)
            assert residue!=0 and pow(residue,(p-1)//2,p)==1
        assert n.bit_length()<=4000*W
        return n,(k,n.bit_length(),M.bit_length(),full.bit_length(),len(ps))
    raise AssertionError('full modulus fallback failed')


if __name__=='__main__':
    for B in (3,5,7,11,13,17,19,23,29,31,43,53):
        n,stats=construction(B)
        print(B,stats,flush=True)
        if B==53:
            print("n =",n,flush=True)
            for p in primes(151):
                if p<=B: continue
                m=n//power_le(p,n)
                r=actual_residue(p,n,m)
                if r and pow(r,(p-1)//2,p)==p-1:
                    print("nonsquare witness:",p,m,r,flush=True)
                    break
            else:
                raise AssertionError("expected finite witness not found")
