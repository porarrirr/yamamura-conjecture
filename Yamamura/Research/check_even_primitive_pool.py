#!/usr/bin/env python3
"""Integer replay for the two-pool 441 obstruction and modulus-eight model."""
from math import isqrt


def prime(n):
    return n > 1 and all(n % t for t in range(2,isqrt(n)+1))


def squarefree(n):
    return all(n % (t*t) for t in range(2,isqrt(n)+1))


def eval_even_cyclotomic(limit):
    levels = {}
    for d in range(1,limit+1,2):
        C = (1 << d) + 1
        for a,v in levels.items():
            if d % a == 0:
                C,r = divmod(C,v)
                assert r == 0
        levels[d] = C
    return levels


def main():
    levels = eval_even_cyclotomic(1001)
    for d,v in levels.items():
        assert v % 8 == (3 if squarefree(d) else 1)
    assert levels[13] == 2731 and prime(levels[13])
    assert levels[17] == 43691 and prime(levels[17])
    # Uniform multiplier windows behind the structural exclusion.
    eligible = lambda M: [t for t in range(M) if t % 4 == 1 and 2*t < M <= 3*t]
    assert all(not eligible(M) for M in (1,5,17))
    assert eligible(13) == [5] and (10*17+1) % 3 == 0
    n = 441
    s = 21
    m = (n+1)//2
    assert n == s*s and 6*2**8 < 4*n < 7*2**8
    odd_orders = [d for d in range(2,s+1) if s % d == 0 and squarefree(d)]
    even_orders = [2*d for d in range(2,m+1) if m % d == 0 and squarefree(d)]
    assert odd_orders == [3,7,21] and even_orders == [26,34,442]
    examined = 0
    for p in range(2,n//2+1):
        if not prime(p):
            continue
        e,pe = 1,p
        while 2*pe <= n:
            if n < 3*pe:
                examined += 1
                assert not (p % 12 in (5,7) and any(pow(2,d,p) == 1 for d in odd_orders))
                assert not (p % 8 == 3 and any(pow(2,d,p) == 1 for d in even_orders))
            e,pe = e+1,pe*p
    p=13
    assert 2*p**2 <= n < 3*p**2
    v = sum(pow(-2,j,p) for j in range(n)) % p
    assert v == 2 and pow(v,(p-1)//2,p) == p-1
    print(f"{len(levels)} modulus-eight values, {examined} eligible pairs and the 13² fallback PASS")


if __name__ == "__main__":
    main()
