#!/usr/bin/env python3
"""Exact extension of the fixed #858 two-place collision certificate."""
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import gcd, lcm

from flint import nmod_poly
from check_all_band_local_silence import (
    exponent_period, geom_mod, harmonic, signed_mod_resultant,
)

# Collision values, depths and period moduli are the pinned arithmetic
# certificate at 4ba5602924decae6ac23cdbd7b461a5acff8d777, not axioms
# about arbitrary harmonic polynomials.
B, E = 14228979681, 624115217
K, B109, F = 5346204708, 48285475, 789902347
S109 = 980876310381
S379 = 94941
T109 = lcm(2,109,108,109**34-1)
T379 = lcm(2,379,378,*(379**d-1 for d in (25,26,86,121)))
SITES = ((13,1444748493,5), (29,1100499304,24), (37,1026250612,15),
         (41,997881999,22), (47,962484326,2), (53,933358755,20),
         (59,908809979,5), (71,869337324,21), (79,848094964,3))


@lru_cache(None)
def reduced_log(x):
    assert 1 <= x <= 2
    z = (x-1)/(x+1)
    a = 2*sum((z**(2*i+1)/(2*i+1) for i in range(66)), Q(0))
    return a, a+2*z**133/(133*(1-z*z))


@lru_cache(None)
def log_interval(n):
    k = n.bit_length()-1
    a,b = reduced_log(Q(2))
    c,d = reduced_log(Q(n,1<<k))
    return k*a+c, k*b+d


def endpoints(n, p, e):
    a,b = log_interval(n)
    c,d = log_interval(p)
    return a+e*c, b+e*d


def check_windows():
    lo = endpoints(B,379,E)[0]
    hi = endpoints(B+1,379,E)[1]
    assert endpoints(3,2,K-1)[1] < lo < hi < endpoints(7,2,K-2)[0]
    assert endpoints(B109,109,F)[1] < lo < hi < endpoints(B109+1,109,F)[0]
    for p,e,b in SITES:
        assert endpoints(b,p,e)[1] < lo < hi < endpoints(b+1,p,e)[0], p


def merge(r,T,s,U):
    g = gcd(T,U)
    assert (s-r)%g == 0
    if U == g:
        return r,T
    k = ((s-r)//g) * pow(T//g,-1,U//g) % (U//g)
    a,M = r+T*k, T*(U//g)
    assert a%T == r and a%U == s%U and 0 <= a < M
    return a,M


def get_unit(n,p,H,G):
    return n*signed_mod_resultant(H,G,n-1,p)%p


def check_site(s,p,b,H,u):
    assert s%p and s%2
    n = s*s
    G = geom_mod(n,H,p)
    assert H.gcd(G).degree() == 0 and get_unit(n,p,H,G) == u != 0
    # Independent powering of X, with exact division first and a separate
    # full-degree resultant scaling; no geometric-sum doubling.
    x = nmod_poly([0,1],p)
    q,r = divmod(x.pow_mod(n,H*(x-1))-1,x-1)
    assert not r and q == G
    assert G
    assert (int(H.resultant(q))*pow(int(H.leading_coefficient()),
                                  n-1-q.degree(),p)*n)%p == u
    assert b == H.degree()


def run():
    check_windows()
    r,T = merge(S109,T109,S379,T379)
    states = {(): (r,T,())}
    hs = {}
    for idx,(p,_,b) in enumerate(SITES):
        H = harmonic(b,p)
        U = lcm(2,p-1,exponent_period(H,p))
        hs[p] = H,U
        wanted = {1,-1} if idx < len(SITES)-1 else {-1}
        nxt = {}
        for v,(r,T,rows) in states.items():
            g = gcd(T,U)
            base = r%g
            found = {}
            for s in range(base,min(U,base+125*g),g):
                if s <= 1 or not s%p:
                    continue
                n = s*s
                u = get_unit(n,p,H,geom_mod(n,H,p))
                ch = pow(u,(p-1)//2,p)
                sign = 1 if ch == 1 else (-1 if ch == p-1 else 0)
                if sign in wanted and sign not in found:
                    check_site(s,p,b,H,u)
                    found[sign] = s,u
                if found.keys() == wanted:
                    break
            assert found.keys() == wanted, (p,v,found)
            for sign,(s,u) in found.items():
                a,M = merge(r,T,s,U)
                nxt[v+(sign,)] = (a,M,rows+((p,b,s,u),))
        states = nxt
        print(f"p={p} -> {len(states)} checked compatible prefixes")
    assert set(states) == {v+(-1,) for v in product((1,-1),repeat=8)}
    for v,(r,T,rows) in states.items():
        assert r%T109 == S109 and r%T379 == S379
        assert 8*(E//2) > (2*(B+1)*(T+2)).bit_length()
        for (p,b,s,u),sign in zip(rows,v):
            H,U = hs[p]
            assert r%U == s%U
            assert pow(u,(p-1)//2,p) == sign%p
    r,T,rows = states[(1,)*8+(-1,)]
    print("all-positive panel, persistent p79 nonsquare:", rows)
    dig = lambda n: sha256(n.to_bytes((n.bit_length()+7)//8,"big")).hexdigest()
    print("symbolic root CRT moduli:", T.bit_length(), dig(r), dig(T))
    assert [row[-1] for row in rows] == [10,20,9,8,25,9,4,3,30]


if __name__ == "__main__":
    run()
