"""Exact search for small K in a necessary-condition superset for #870."""
from math import isqrt
from itertools import chain
import sys


def sieve(limit):
    prime = bytearray([1]) * (limit + 1)
    prime[0] = prime[1] = 0
    for p in range(2, isqrt(limit)+1):
        if prime[p]:
            prime[p*p::p] = bytes(1 + (limit-p*p)//p)
    return prime


def check(H=10**6):
    # The p^2 < K case gives p <= sqrt(H); otherwise K >= (p-1)*3.
    pmax = max(isqrt(H), 1 + H//3)
    if not 3 <= pmax < 1284239**2:
        raise ValueError("Unsupported cutoff")
    prime = sieve(pmax)
    pairs = trials = divisors = 0
    for p in range(3,pmax+1,2):
        if not prime[p]:
            continue
        cmax = H//(p-1)
        fmax = (p-3)//2
        if H <= p*p:
            # f prime and f<=C.
            fmax = min(fmax,cmax)
        for f in range(3,fmax+1,2):
            if not prime[f] and p**3-1>H:
                # A proper divisor d>=3 forces p^d-1|K.
                continue
            # For prime f the cofactor C=Phi_f(p)/n is at least f:
            # C=1 would give b=1 at p<n. For composite f use C>=1.
            cmin = f if prime[f] else 1
            if cmin>cmax:
                continue
            T=(p**f-1)//(p-1)
            cmax_here = min(cmax, T//1284239**2)
            if cmax_here<cmin:
                continue
            pairs += 1
            if prime[f]:
                # Except f itself, all prime factors of C are 1 modulo 2f.
                # For odd prime f, f^2 cannot divide Phi_f(p): expand at p=1 mod f.
                # The two alternatives are C=1 mod 2f, C=f(1 mod 2f).
                candidates = chain(range(1+2*f,cmax_here+1,2*f),
                                   range(f,cmax_here+1,2*f*f))
            else:
                # A proper divisor d>=3 gives (p^d-1)/(p-1) | C.
                d = next(d for d in range(3,f,2) if f%d==0)
                step = (p**d-1)//(p-1)
                candidates = range(step,cmax_here+1,step)
            for C in candidates:
                trials += 1
                if T%C:
                    continue
                divisors += 1
                n=T//C
                q=isqrt(n)
                if q*q==n:
                    raise AssertionError((p,f,C,q))
    print('H, pairs, trials, divisors, squares:', H,pairs,trials,divisors,0)


if __name__=='__main__':
    check(*map(int,sys.argv[1:]))
