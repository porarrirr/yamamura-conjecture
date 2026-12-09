#!/usr/bin/env python3
"""Exact controls for near-half offset character independence (Python/SymPy)."""
from itertools import product
from math import prod, gcd
from sympy import factorint, isprime, jacobi_symbol, legendre_symbol, primerange, n_order
from sympy.ntheory.modular import crt

R = (5, 13, 17, 29, 37, 41, 53, 61)
rows = {}
def eps(r):
    return -1 if r%8==1 else 1
def sign_at(r,s):
    k,d,qs=rows[r]
    if any((s*s-k)%q==0 for q in qs): return 0
    return eps(r)*int(jacobi_symbol(s*s-k,d))
local_checks = prime_checks = 0
for r in R:
    assert isprime(r) and r % 4 == 1
    k = r - 2
    C = (2**r + 1) // 3
    fs = factorint(C)
    assert prod(int(q)**int(e) for q,e in fs.items()) == C
    d = prod(int(q) for q,e in fs.items() if e % 2)
    qs = [int(q) for q,e in fs.items() if e % 2]
    assert d % 8 == 3 and qs
    for q in fs:
        assert isprime(q) and n_order(2,q) == 2*r and q > k
    for q in qs:
        z = 1 + int(legendre_symbol(k,q))
        if q <= 100000:
            vals = [int(legendre_symbol(s*s-k,q)) for s in range(q)]
            assert vals.count(0) == z
            assert vals.count(1) == (q-z-1)//2
            assert vals.count(-1) == (q-z+1)//2
            local_checks += q
    rows[r] = (k,d,[int(q) for q in fs])
    for s in range(3, 2000, 2):
        p = (s*s-k)//2
        if p > 3 and 3*p > s*s and isprime(p):
            assert int(legendre_symbol(3*(2**r+1),p)) == sign_at(r,s)
            prime_checks += 1
assert all(gcd(rows[r][1],rows[t][1])==1 for i,r in enumerate(R) for t in R[:i])

# Independent exact CRT construction for all 16 sign patterns, while keeping
# the root and every candidate polynomial nonzero at each modulus prime.
rs = (13,17,29,37)
ks = [rows[r][0] for r in rs]
small = list(primerange(3,2*len(rs)+2))
mods = [2]+small
for r in rs:
    mods.extend(rows[r][2])
assert len(mods)==len(set(mods))
patterns=0
for signs in product((-1,1),repeat=len(rs)):
    residues=[1]
    for q in small:
        residues.append(next(s for s in range(1,q) if all((s*s-k)%q for k in ks)))
    for r, sign in zip(rs, signs):
        k,d,qs=rows[r]
        for i,q in enumerate(qs):
            goal=eps(r)*sign if q==next(v for v in qs if d%v==0) else 1
            residues.append(next(s for s in range(1,q) if all((s*s-h)%q for h in ks) and (d%q!=0 or legendre_symbol(s*s-k,q)==goal)))
    a,M=map(int,crt(mods,residues))
    assert a%2==1 and gcd(a,M)==1
    assert all(gcd((a*a-k)//2,M)==1 for k in ks)
    assert tuple(sign_at(r,a) for r in rs)==signs
    # For primes not dividing M and <=1000, verify a residue avoiding all
    # roots; above 2J+1 this follows in general by the degree bound.
    for q in primerange(3,1000):
        if M%q:
            assert any(s and all((s*s-k)%q for k in ks) for s in range(q))
    patterns+=1
print('r, k, d, full prime support:')
for r,(k,d,qs) in rows.items(): print(r,k,d,qs)
print('local residue checks',local_checks,'prime reciprocity checks',prime_checks,'CRT sign patterns',patterns,'modulus',M)

# Search actual simultaneous prime candidates independently for modest roots.
# This is only a finite control; Schinzel H is not computationally verified.
actual={}
hard_all_positive=None
for s in range(3,5000000,2):
    if not isprime(s): continue
    ps=[(s*s-k)//2 for k in ks]
    if 3*min(ps)<=s*s or not all(isprime(p) for p in ps): continue
    signs=tuple(sign_at(r,s) for r in rs)
    if 0 not in signs: actual.setdefault(signs,(s,ps))
    n=s*s
    Q=1<<(n.bit_length()-1)
    if signs==(1,)*len(rs) and 6*Q<=4*n<7*Q:
        hard_all_positive=(s,n,ps)
    if hard_all_positive is not None and s>=1000000: break
print('simultaneous prime examples',len(actual))
for signs,example in sorted(actual.items()): print(signs,example)
print('hard-quarter all-positive',hard_all_positive,'last root scanned',s)
