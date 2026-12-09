#!/usr/bin/env python3
"""Exact arithmetic controls for private square-seed filters; not a Lean proof."""
from math import isqrt, prod

SMALL = (3, 5, 7, 13, 17, 31)

def factors(n):
    out = {}
    d = 2
    while d*d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0)+1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        out[n] = 1
    return out

def subsets(ps):
    terms = [(1, 1)]
    for p in ps:
        terms += [(d*p, -sign) for d,sign in terms]
    return terms

def exact_phi_twice(m):
    terms = subsets(factors(m))
    a = prod((1 << (m//d))+1 for d,sign in terms if sign==1)
    b = prod((1 << (m//d))+1 for d,sign in terms if sign==-1)
    v,r = divmod(a,b)
    assert r == 0
    return v

def mod_phi_twice(m, ps, ell):
    # This evaluator deliberately declines singular Mobius quotients.
    z=1
    for d,sign in subsets(ps):
        w=(1+pow(2,m//d,ell))%ell
        if w==0:
            return None
        z=z*(w if sign==1 else pow(w,-1,ell))%ell
    return z

def char(x, p):
    return pow(x%p,(p-1)//2,p)

def is_prime(n):
    return n>1 and factors(n)=={n:1}

def main():
    # Verify the finite character tables, over a full period.
    for a in range(1, 120, 2):
        assert char(1+pow(2,a,5),5) == (4 if a%4==1 else 1)
        assert char(1+pow(2,a,7),7) == (1 if a%3==0 else 6)
        e = (a//3)%4 if a%3==0 else a%3
        assert char(1+pow(2,a,13),13) == (1 if e==1 else 12)
        assert char(1+pow(2,a,17),17) == (16 if a%8 in (1,7) else 1)
        assert char(1+pow(2,a,31),31) == (30 if a%5 in (1,4) else 1)
    nchecks=0
    for s in range(3,302,2):
        ps=factors(s)
        if len(ps)<2:
            continue
        V=exact_phi_twice(s*s)
        for ell in SMALL:
            assert char(V,ell)==1,(s,ell)
            if ell!=3:
                assert mod_phi_twice(s*s,ps,ell)==V%ell
            nchecks+=1
    # Verify index, gap precondition, nonsquareness on small controls.
    lowered=0
    for s in range(3,202,2):
        ps=factors(s)
        if len(ps)<2:continue
        rad=prod(ps)
        for q,a in ps.items():
            if a<2:continue
            m=s*s//q
            assert m%rad==0 and m//rad>=rad
            # ceil half of each index exponent recovers the original seed.
            assert prod(r**((v+1)//2) for r,v in factors(m).items())==s
            V=exact_phi_twice(m)
            assert isqrt(V)**2!=V
            lowered+=1
    # Genuine exception conditions; trial division proves primality.
    cases=[(7,4363953127297,5),(21,3529,17),(9,135433,5),(9,272010961,7)]
    for t,p,ell in cases:
        assert is_prime(p) and p%8==1 and p>t
        order=2*t*t
        assert pow(2,order,p)==1
        assert all(pow(2,order//q,p)!=1 for q in factors(order))
        s=t*p
        z=mod_phi_twice(s*s,tuple(factors(t))+(p,),ell)
        assert z is not None and char(z,ell)==1 and char(p,ell)==ell-1
        print(f'exception t={t}, p={p}: witness ell={ell}, V mod ell={z}, p mod ell={p%ell}')
    print(f'PASS: 300 character table entries, {nchecks} exact local controls, {lowered} lowered-index controls, {len(cases)} certified exceptional pairs')

if __name__=='__main__': main()
