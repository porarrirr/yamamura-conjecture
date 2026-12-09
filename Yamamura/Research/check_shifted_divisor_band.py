#!/usr/bin/env python3
"""Exact checks of shifted-divisor second-band witnesses, not target coverage."""
from collections import Counter, defaultdict
from itertools import combinations
from math import isqrt
import sys
from sympy import factorint, jacobi_symbol, n_order, primerange, resultant, Poly, symbols


def squarefree_divisors(n):
    ps = list(factorint(n))
    ds = [1]
    for p in ps:
        ds += [d*int(p) for d in ds]
    return ds[1:]


def cyclo2(r, sign):
    # Φ_r(2) for sign=-1, Φ_{2r}(2) for sign=+1, r odd squarefree.
    ps = list(factorint(r))
    a = b = 1
    for k in range(len(ps)+1):
        for cc in combinations(ps, k):
            d = r
            for p in cc:
                d //= int(p)
            if k % 2:
                b *= (1 << d) + sign
            else:
                a *= (1 << d) + sign
    assert a % b == 0
    return a // b


def dyadic_hard(n):
    q = 1 << (n.bit_length()-1)
    return 6*q <= 4*n < 7*q


def label(n, p):
    """Includes ALL orders, not just squarefree orders guaranteed by the theorem."""
    u = pow(2, n, p)
    out = []
    if p % 8 == 3 and (2*u) % p == 1:
        out.append('plus1-even')
    if p % 8 == 3 and u == (-4) % p:
        out.append('minus2-even')
    if pow(15, (p-1)//2, p) == p-1:
        if u == 4 % p:
            out.append('minus2-odd')
        if (4*u) % p == 1:
            out.append('plus2-odd')
    if pow(3, (p-1)//2, p) == p-1 and u == 8 % p:
        t=n-3
        while t%2==0: t//=2
        v=pow(2,t,p)
        if v==1: out.append('minus3-odd')
        if v==p-1: out.append('minus3-even')
    if pow(3, (p-1)//2, p) == p-1:
        # Use the odd part of n+3 to guarantee odd order.
        t=n+3
        while t%2==0: t//=2
        if pow(2,t,p)==1: out.append('plus3-odd')
    if out:
        # Different shifts may coincide at small primes (notably p=7).
        C = (u+1)*pow(3, -1, p) % p
        assert pow(C, (p-1)//2, p) == p-1
    return out


def direct_resultant(n,p,e):
    q=p**e
    a=[0]*(n+1)
    a[0]=q%p
    for k in range(1,n+1):
        t=k;v=0
        while t%p==0: t//=p;v+=1
        assert v<=e
        a[k]=0 if v<e else pow(t,-1,p)
    x=symbols('x')
    g=Poly.from_list([1]*n,x,modulus=p)
    f=Poly.from_list(a[::-1],x,modulus=p)
    R=int(resultant(g,f))%p
    expect=pow((pow(2,n,p)+1)*pow(3,-1,p)%p,q,p)*pow(pow(2,-1,p),q*(n-1),p)%p
    assert R==expect,(n,p,e,R,expect)
    return R


def scan(S):
    hit = defaultdict(dict)
    triples = Counter()
    ramified = Counter()
    for P in primerange(5, S*S//2+1):
        p = int(P)
        q = p
        e = 1
        while 2*q <= S*S:
            lo = isqrt(2*q-1)+1
            hi = min(S,isqrt(3*q-1))
            for s in range(lo | 1, hi+1, 2):
                n = s*s
                for lab in label(n,p):
                    triples[lab] += 1
                    if n % p == 0:
                        ramified[lab] += 1
                    hit[s].setdefault(lab,(p,e))
            q *= p
            e += 1
    count = Counter()
    hard = Counter()
    examples = {}
    for s in range(3,S+1,2):
        labs = hit[s]
        for lab in labs:
            count[lab] += 1
            if dyadic_hard(s*s):
                hard[lab] += 1
        new = set(labs)-{'plus1-even'}
        if new and 'plus1-even' not in labs:
            count['new-only'] += 1
            if dyadic_hard(s*s):
                hard['new-only'] += 1
                for lab in sorted(new):
                    examples.setdefault(lab,(s,s*s,labs))
        if new:
            count['new-union'] += 1
            if dyadic_hard(s*s):
                hard['new-union'] += 1
        if labs:
            count['combined'] += 1
            if dyadic_hard(s*s):
                hard['combined'] += 1
    print('scope odd roots 3..',S,'candidate triples',dict(triples),'ramified',dict(ramified))
    print('distinct roots',dict(count),'hard quarter',dict(hard),'hard new-only examples',examples)
    direct = 0
    for s,labs in hit.items():
        n=s*s
        if n>625: continue
        for p,e in set(labs.values()):
            assert direct_resultant(n,p,e) != 0
            direct+=1
    synthetic = 0
    for p,e in [(5,1),(7,1),(11,1),(13,1),(17,1),(5,2),(7,2),(11,2)]:
        for n in range(2*p**e+1,3*p**e,2):
            direct_resultant(n,p,e)
            synthetic+=1
    print('direct modular resultant controls',direct,'additional band controls',synthetic)
    print('hard-quarter roots in scope',sum(dyadic_hard(s*s) for s in range(3,S+1,2)))
    return hit


def cyclotomic_checks(R):
    tested=0;factored=0;negative=0;imprimitive=0;even=0
    for r in range(3,R+1,2):
        fs=factorint(r)
        if max(fs.values())!=1: continue
        N=cyclo2(r,-1)
        M=cyclo2(r,+1)
        assert N%12==7 and M%8==3
        expected=-1 if len(fs)>1 or r%4==1 else 1
        assert jacobi_symbol(15,N)==expected
        assert jacobi_symbol(-1,M)==-1
        assert jacobi_symbol(3,N)==-1
        if r!=3:
            e3=-1 if len(fs)>1 or r%3==1 else 1
            assert jacobi_symbol(3,M)==e3
        tested+=1
        # Full factorization of small cyclotomic values only.
        if max(N.bit_length(),M.bit_length())>65: continue
        fn=factorint(N);fm=factorint(M)
        for p in fn:
            d=int(n_order(2,p))
            assert d>1 and r%d==0
            assert r==d or r==d*p
            if r!=d: imprimitive+=1
        if expected==-1:
            assert any(jacobi_symbol(15,p)==-1 and a%2 for p,a in fn.items())
            negative+=1
        if all(int(p)%8 in (1,7) for p in fs):
            candidates=[p for p,a in fm.items() if p%8==3 and a%2]
            assert candidates and all(n_order(2,p)==2*r for p in candidates)
            even+=1
        factored+=1
    print('cyclotomic exact values',tested,'fully factored',factored,'negative odd-order cases',negative,'imprimitive controls',imprimitive,'minus2 primitive cases',even)

if __name__=='__main__':
    S=int(sys.argv[1]) if len(sys.argv)>1 else 1001
    R=int(sys.argv[2]) if len(sys.argv)>2 else 301
    cyclotomic_checks(R)
    h=scan(S)
    # n=25 is in the hard dyadic quarter and misses all seven relaxed sign classes.
    if S>=5:
        assert not h[5]
        assert dyadic_hard(25)
