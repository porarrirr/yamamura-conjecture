"""Finite common prime-band check; no claim of an asymptotic proof."""
from math import isqrt
from time import perf_counter


def primes_to(x):
    a = bytearray(b'\x01') * (x + 1)
    a[:2] = b'\0\0'
    for p in range(2, isqrt(x) + 1):
        if a[p]:
            a[p*p::p] = b'\0' * ((x-p*p)//p+1)
    return [p for p in range(3, x+1, 2) if a[p]]


def squarefree_to(x, primes):
    a = bytearray(b'\x01') * (x+1)
    a[0] = 0
    for p in [2] + primes:
        if p*p > x:
            break
        a[p*p::p*p] = b'\0' * (x//(p*p))
    return a


def scan(X):
    primes = primes_to(X)
    P = [p for p in primes if 4*p > 3*X and p < X]
    M = 3*X//2
    sf = squarefree_to(M, primes)
    candidates = [d for d in range(1, M+1, 4) if sf[d]]
    # Zero is not evidence of a quadratic nonresidue.
    survivors = [d for d in candidates
                 if all(pow(d%p, (p-1)//2, p) != p-1 for p in P)]
    assert 1 in survivors
    degrees = []
    for d in survivors:
        if d == 1:
            continue
        for t in range(1, isqrt(M//d)+1, 2):
            n = d*t*t
            if X <= n <= M:
                assert all(n%p != 0 for p in P)
                degrees.append(n)
    return len(P), len(candidates), survivors, sorted(degrees)


if __name__ == '__main__':
    for X, expected in [(16,[1,13,17]), (32,[1,5,33]), (64,[1,57])]:
        assert scan(X)[2] == expected
    start = perf_counter()
    X = 128
    total = blocks = 0
    while X <= 1_000_000:
        _, count, survivors, degrees = scan(X)
        assert survivors == [1], (X, survivors, degrees)
        total += count
        blocks += 1
        last = 3*X//2
        X = last+1
    assert (blocks, last, total) == (23, 1454533, 884112)
    print('blocks', blocks, 'covered', 128, last,
          'kernel-block pairs', total, 'seconds', perf_counter()-start)
