"""Exact finite certificates for the semiprime reciprocity route (#1).

Python >= 3.9, standard library only. No probable-prime assumptions.
The finite tree search terminates at an empty generation, not a depth cutoff.
"""
from fractions import Fraction
from functools import lru_cache
from math import comb, gcd, isqrt, prod

P = (19, 23, 31, 43, 47, 59, 67, 71, 79)
# Complete factor lists for the reduced numerator of H_p.
FACTORS = {
    19: (37, 7440427),
    23: (761, 583859),
    31: (109, 2667653736673),
    43: (140473, 570553, 6639593),
    47: (911, 2621, 47137, 2493837527),
    59: (302847730177, 49738708893463),
    67: (1423, 15919, 6883523, 90109775361961),
    71: (173, 599, 6379599021097, 4581480301357),
    79: (4868007055309996043055960217131137,),
}
# Lucas certificates: n -> (base, complete factorization of n-1).
CERTS = {
    1506443: (5, {2: 1, 7: 1, 107603: 1}),
    3468233: (3, {2: 3, 37: 1, 11717: 1}),
    4052549: (2, {2: 2, 19: 1, 53323: 1}),
    4650617: (3, {2: 3, 59: 2, 167: 1}),
    6639593: (3, {2: 3, 829949: 1}),
    6883523: (2, {2: 1, 83: 1, 41467: 1}),
    7440427: (5, {2: 1, 3: 2, 7: 1, 59051: 1}),
    19716649: (22, {2: 3, 3: 1, 7: 1, 117361: 1}),
    54231949: (10, {2: 2, 3: 2, 1506443: 1}),
    197166491: (2, {2: 1, 5: 1, 19716649: 1}),
    2373362731: (3, {2: 1, 3: 2, 5: 1, 109: 1, 113: 1, 2141: 1}),
    2493837527: (5, {2: 1, 25033: 1, 49811: 1}),
    6399369983: (5, {2: 1, 59: 1, 54231949: 1}),
    37973803697: (3, {2: 4, 2373362731: 1}),
    54541432159: (3, {2: 1, 3: 1, 2621: 1, 3468233: 1}),
    204779839457: (3, {2: 5, 6399369983: 1}),
    302847730177: (7, {2: 9, 3: 1, 197166491: 1}),
    2667653736673: (5, {2: 5, 3: 1, 104729: 1, 265333: 1}),
    4581480301357: (2, {2: 2, 3: 1, 7: 1, 54541432159: 1}),
    6379599021097: (10, {2: 3, 3: 1, 7: 1, 37973803697: 1}),
    49738708893463: (3, {2: 1, 3: 1, 29: 1, 70537: 1, 4052549: 1}),
    90109775361961: (7, {2: 3, 3: 3, 5: 1, 31: 1, 83: 1, 281: 1, 115399: 1}),
    21682283942554644151: (7, {2: 1, 3: 2, 5: 2, 7: 1, 33613: 1, 204779839457: 1}),
    8177690211773909587991161: (11, {2: 3, 3: 1, 5: 1, 7: 1, 449: 1, 21682283942554644151: 1}),
    4868007055309996043055960217131137: (3, {2: 7, 4650617: 1, 8177690211773909587991161: 1}),
}
EXPECTED = {19: (25, 7), 23: (3, 2), 31: (26, 6), 43: (27, 4),
            47: (24, 6), 59: (23, 6), 67: (3, 2), 71: (45, 7), 79: (3, 2)}
SQUARE_WITNESS = {19: (127, 56), 23: (191, 73), 31: (337, 46),
                  43: (631, 592), 47: (739, 182), 59: (1163, 288),
                  67: (41, 17), 71: (1697, 1180), 79: (47, 5)}


@lru_cache(None)
def prime(n):
    assert n >= 2
    if n < 10**6:
        assert all(n % d for d in range(2, isqrt(n)+1)), n
        return True
    a, fs = CERTS[n]
    assert all(2 <= r < n and e > 0 and prime(r) for r, e in fs.items())
    assert prod(r**e for r, e in fs.items()) == n-1
    assert pow(a, n-1, n) == 1
    assert all(gcd(pow(a, (n-1)//r, n)-1, n) == 1 for r in fs)
    return True


def v(n, p):
    assert n != 0
    e = 0
    while n % p == 0:
        e += 1
        n //= p
    return e


def hfloor(n, p):
    assert n >= 1
    h = 0
    while n >= p:
        h += 1
        n //= p
    return h


def powersum(B, j):
    # Sum i^j, 0 <= i < B, with 0^0=1.
    S = []
    for k in range(j+1):
        s, r = divmod(B**(k+1) - sum(comb(k+1, i)*S[i] for i in range(k)), k+1)
        assert r == 0
        S.append(s)
    return S[j]


class Harmonic:
    def __init__(self, p):
        assert prime(p) and p % 2
        self.p = p

    @lru_cache(None)
    def prefix(self, K, j):
        p = self.p
        M = p**K
        a = [0]
        for r in range(1, p):
            a.append((a[-1] + pow(pow(r, -1, M), j+1, M)) % M)
        return a

    def units(self, n, K):
        p = self.p
        B, r = divmod(n, p)
        return sum((-p)**j * (powersum(B, j)*self.prefix(K, j)[-1]
                   + B**j*self.prefix(K, j)[r]) for j in range(K)) % p**K

    def scaled(self, n, K):
        # p^h H_n modulo p^K, h=floor(log_p n).
        p = self.p
        h = hfloor(n, p)
        return sum(p**(h-j)*self.units(n//p**j, K-h+j)
                   for j in range(h+1) if K-h+j > 0) % p**K

    def hmod(self, n, k):
        p = self.p
        h = hfloor(n, p)
        x = self.scaled(n, h+k)
        assert x % p**h == 0
        return x//p**h

    def tree(self):
        p = self.p
        pref = self.prefix(1, 0)
        nodes = [n for n in range(1, p) if pref[n] == 0]
        out = []
        levels = 0
        while nodes:
            new = []
            for n in nodes:
                z = self.hmod(n, 2)
                assert z % p == 0
                out.append((n, z))
                target = -(z//p) % p
                new.extend(n*p+r for r, t in enumerate(pref) if t == target)
            nodes = new
            levels += 1
        return out, levels


def check_tree(p):
    H = Harmonic(p)
    out, levels = H.tree()
    assert (len(out), levels) == EXPECTED[p]
    # If n were an eligible prime q with (p/q)=-1, Euler's criterion
    # would force this power to equal q-1. No compositeness oracle needed.
    candidates = [(n, pow(p, (n-1)//2, n)) for n, z in out
                  if z == p*p-p and n % 4 == 3 and n != p]
    assert candidates == ([(44674823, 31897514)] if p == 19 else [])
    assert all(a != n-1 for n, a in candidates)
    deep = [n for n, z in out if z == 0 and n % 4 == 3 and n % p]
    assert deep == ([893859, 922703] if p == 31 else [])
    # Independent direct coefficient checks, including positive nodes at small n.
    for n in range(1, 3*p+1):
        h = hfloor(n, p)
        M = p**(h+3)
        direct = sum(p**(h-v(k,p))*pow(k//p**v(k,p), -1, M)
                     for k in range(1, n+1)) % M
        assert H.scaled(n, h+3) == direct
    H.prefix.cache_clear()
    print('tree', p, len(out), levels, 'potential semiprime exceptions', candidates,
          'deep odd cofactors', deep)


def check_numerator(p):
    H = sum((Fraction(1, i) for i in range(1, p+1)), Fraction(0))
    assert prod(FACTORS[p]) == H.numerator
    assert all(prime(q) for q in FACTORS[p])
    eligible = []
    for q in FACTORS[p]:
        if q != p and q % 4 == 3 and pow(q, (p-1)//2, p) == p-1:
            assert H.denominator % q
            residue = (H.numerator + q*H.denominator) % (q*q)
            assert residue != 0
            eligible.append((q, residue))
    print('numerator', p, H.numerator, 'oriented singular primes', eligible)


def check_square(p):
    n = p*p
    l, expected = SQUARE_WITNESS[p]
    assert prime(l) and l > 3 and n % l
    Q = l
    while Q*l <= n:
        Q *= l
    assert 2*Q <= n < 3*Q and Q <= n < l*Q
    u = n*(pow(2,n,l)+1)*pow(3,-1,l) % l
    assert u == expected and pow(u,(l-1)//2,l) == l-1
    print('square', n, l, Q, u)


def main():
    for p in P:
        assert prime(p) and p % 4 == 3
        check_tree(p)
        check_numerator(p)
        check_square(p)
    # Known obstruction: the chosen orientation for n=21 is p=3, q=7.
    assert pow(3, (7-1)//2, 7) == 6
    H7 = sum((Fraction(1,i) for i in range(1,8)), Fraction(0))
    assert v((H7+3).numerator,3) - v((H7+3).denominator,3) >= 2
    # This is a failure of the sufficient criterion, not of Yamamura.
    print('certified all prime cofactors for', P, 'and verified the n=21 obstruction')
    print('primality cache', prime.cache_info())


if __name__ == '__main__':
    main()
