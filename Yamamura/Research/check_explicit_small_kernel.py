"""Exact finite part of the first-band certificate (Python standard library)."""
from bisect import bisect_right
from math import isqrt
from time import perf_counter

D = 100_000
B = 2800
P = 20_000
LOW = 21


def primes_to(n):
    s = bytearray(b'\1') * (n + 1)
    s[:2] = b'\0\0'
    for i in range(2, isqrt(n) + 1):
        if s[i]:
            s[i*i::i] = b'\0' * ((n-i*i)//i + 1)
    return [i for i in range(3, n+1, 2) if s[i]]


def cover_large():
    ps = primes_to(P)
    sqfree = bytearray(b'\1') * (D+1)
    for p in [2] + ps:
        if p*p > D:
            break
        sqfree[p*p::p*p] = b'\0' * (D//(p*p))
    ds = [d for d in range(5, D+1, 4) if sqfree[d]]
    full = sum(1 << ((d-1)//4) for d in ds)
    J = (D-1)//4+1
    masks = [0] * (4*(B-2-LOW))
    powcnt = assign = audit = 0
    for p in ps:
        r = bytearray(b'\1') * p
        r[0] = 0
        for i in range(1, (p+1)//2):
            r[i*i % p] = 0
        bb = bytearray((p+7)//8)
        for j in range(p):
            if r[(4*j+1) % p]:
                bb[j//8] |= 1 << (j%8)
        pat = int.from_bytes(bb, 'little')
        repeat = ((1 << (p*((J+p-1)//p)))-1)//((1 << p)-1)
        neg = full & (pat*repeat)
        if p in (3, 5, 7, 11, 97, 997, 9973, 19997):
            # Independent Euler criterion, including zeros.
            for d in ds:
                assert ((neg >> ((d-1)//4)) & 1) == (pow(d % p, (p-1)//2, p) == p-1)
                audit += 1
        q = p
        while q < 1 << B:
            b = q.bit_length()-1
            # Only these dyadic shells can have lower endpoint in [q,2q).
            for k in (b-2, b-1):
                if LOW <= k < B-2:
                    for a in range(4,8):
                        if q <= a << k and 2*q >= (a+1) << k:
                            masks[4*(k-LOW)+a-4] |= neg
                            assign += 1
            q *= p
            powcnt += 1
    assert all(m == full for m in masks), 'uncovered kernel/block pair'
    print('large: kernels',len(ds),'primes',len(ps),'powers',powcnt,
          'assignments',assign,'blocks',len(masks),'Euler audits',audit,flush=True)
    assert 2**33 > 8_000_000_000
    # log(2) > 56/81 from 2*(1/3 + (1/3)^3/3).
    assert 160*(B-1)*56 > 3*D*81


def cover_small():
    N = 1 << (LOW+2)
    ps = primes_to(N)
    count = tries = maxtrials = 0
    for n in range(5,N,4):
        if isqrt(n)**2 == n:
            continue
        i = bisect_right(ps,n)-1
        t = 0
        while i >= 0 and 2*ps[i] > n:
            p = ps[i]
            t += 1
            if p == n or pow(n % p,(p-1)//2,p) == p-1:
                break
            i -= 1
        else:
            raise AssertionError(('uncovered nonsquare degree',n))
        tries += t
        count += 1
        maxtrials = max(maxtrials,t)
    print('small: nonsquares',count,'prime trials',tries,'max trials',maxtrials,flush=True)


if __name__ == '__main__':
    start = perf_counter()
    cover_large()
    cover_small()
    print('PASS; seconds',perf_counter()-start)
