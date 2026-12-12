#!/usr/bin/env python3
"""Independent exact controls for quotient-signature collision mass.
No factorization of an unverified large cofactor is used."""
import itertools
import math
import random
import sympy as sp

X = sp.Symbol('X')

def sig(a, probes):
    out = 0
    for i, p in enumerate(probes):
        v = int(sp.legendre_symbol(a % p, p))
        assert v != 0
        out |= (v == -1) << i
    return out

def span(rows):
    W = {0}
    for v in rows:
        W |= {w ^ v for w in W}
    return W

def valuation(a, p):
    assert a != 0
    k = 0
    while a % p == 0:
        a //= p
        k += 1
    return k

def actual_norms(n):
    L = math.lcm(*range(1, n+1))
    A = sp.Poly(L + sum((L//k)*X**k for k in range(1, n+1)), X)
    result = {}
    for d in sp.divisors(n)[1:]:
        P = sp.Poly(sp.cyclotomic_poly(d, X), X)
        result[d] = int(P.resultant(A.rem(P)))
        assert result[d] > 0
    G = sp.Poly(sum(X**j for j in range(n)), X)
    assert math.prod(result.values()) == int(G.resultant(A.rem(G)))
    return result

def leading_norm_residues(n, p):
    pe = p
    while pe*p <= n:
        pe *= p
    m = n//pe
    # Construct the actual p-integral coefficient reduction p^e F_n mod p.
    # Only the terms indexed by multiples of pe survive.
    A = sp.Poly(sum(pow(k,-1,p)*X**(pe*k) for k in range(1,m+1)), X, modulus=p)
    H = sp.Poly(sum(pow(k,-1,p)*X**k for k in range(1,m+1)), X, modulus=p)
    result = {}
    for d in sp.divisors(n)[1:]:
        P = sp.Poly(sp.cyclotomic_poly(d, X), X, modulus=p)
        v = int(P.resultant(A.rem(P))) % p
        w = int(P.resultant(H.rem(P))) % p
        assert v == w  # independent direct full-degree reduction vs compressed
        result[d] = v
    return result

def stationary_row(n,p):
    assert sp.isprime(p) and p>n and (p-1)%n==0
    g = int(sp.primitive_root(p)); h = pow(g,(p-1)//n,p)
    assert pow(h,n,p)==1 and all(pow(h,n//q,p)!=1 for q in sp.factorint(n))
    inv = [0]+[pow(k,-1,p) for k in range(1,n+1)]
    inv2 = [0]+[pow(k,-1,p*p) for k in range(1,n+1)]
    roots = []
    z = 1
    for i in range(1,n):
        z = z*h%p
        u=inv[n]
        for k in range(n-1,0,-1):
            u=(u*z+inv[k])%p
        if (u*z+1)%p:
            continue
        # F'_n(z)=0 mod p, so evaluation is unchanged modulo p^2
        # when replacing this representative by its root-of-unity lift.
        v=inv2[n]
        for k in range(n-1,0,-1):
            v=(v*z+inv2[k])%(p*p)
        v=(v*z+1)%(p*p)
        assert v%p==0 and v!=0
        roots.append((i,z,n//math.gcd(i,n),v//p))
    return roots

def check_actual():
    R=actual_norms(49)
    probes=list(sp.primerange(3,50))
    assert all(math.gcd(v,math.prod(sp.primerange(2,50)))==1 for v in R.values())
    W=span(sig(v,probes) for v in R.values())
    assert len(W)==4 and math.gcd(*R.values())==1
    assert [sig(v,[11,19]) for v in R.values()]==[1,3]
    bandmask=sum(1<<i for i,p in enumerate(probes) if 49/2<p<49)
    assert all((w&bandmask)==0 for w in W)
    ell=88725463
    assert sp.isprime(ell) and [valuation(v,ell) for v in R.values()]==[1,0]
    H=span([sig(ell,probes)])
    assert len(H)==2 and W.intersection(H)=={0} and sig(ell,probes)&bandmask
    # Direct division of an actual known odd prime factor checks the sign update.
    assert sig(R[7]//ell,probes)==sig(R[7],probes)^sig(ell,probes)
    print('hard n=49: exact norms, rank 2, band-one zero, projected rank 2, band-preserving lower rank 1')

    n=1089; cutoff=11; probes=[7,11]; ell=2179
    cols={d:0 for d in sp.divisors(n)[1:]}
    for p in sp.primerange(2,cutoff+1):
        res=leading_norm_residues(n,p)
        assert all(res.values())
        if p in probes:
            for d,v in res.items():
                cols[d] |= sig(v,[p]) << probes.index(p)
    assert len(span(cols.values()))==4 and sig(ell,probes)==0
    roots=stationary_row(n,ell)
    assert roots==[(528,2015,33,1441),(574,1446,1089,1965)]
    # The actual common odd-valuation prime lies in the neutral signature class.
    # Its collision index contribution cannot count in the filtered mass bound.
    least={}
    a=cutoff+1
    while len(least)<3:
        if math.gcd(a,math.prod(sp.primerange(2,cutoff+1)))==1 and all(e==1 for e in sp.factorint(a).values()):
            v=sig(a,probes)
            if v and v not in least:
                least[v]=a
        a+=1
    assert least=={3:13,2:29,1:31}
    assert math.prod(least.values())==11687
    print('n=1089 (not hard): exact common row at 2179, zero projected signature, rank 2, filtered mass squared >=11687 under full square')

def check_linear():
    # Exhaustive individual vector-space identities on random small prime-row
    # matrices. These are algebra tests, not substitutes for the actual norms.
    rng=random.Random(20261209)
    for _ in range(2000):
        r=rng.randrange(1,6); t=rng.randrange(1,6); k=rng.randrange(1,8)
        masks=[rng.randrange(1<<r) for _ in range(k)]
        signs=[rng.randrange(1<<t) for _ in range(k)]
        H=span([rng.randrange(1<<t) for _ in range(rng.randrange(4))])
        def T(x, outside=False):
            y=0
            for a,b in zip(masks,signs):
                if bin(x&a).count("1")%2 and (not outside or b not in H):
                    y^=b
            return y
        W={T(x) for x in range(1<<r)}
        rank=len(W).bit_length()-1
        inter=len(W&H).bit_length()-1
        reps={min(y^h for h in H) for y in W}
        assert len(reps)==1<<(rank-inter)
        assert all((T(x)^T(x,True)) in H for x in range(1<<r))
        # Choose a linear section of W modulo H.
        V={0}; Q={0}
        for x in range(1,1<<r):
            y=T(x)
            if any((y^z) in H for z in Q):
                continue
            V |= {v^x for v in V}; Q |= {z^y for z in Q}
        d=rank-inter
        assert len(V)==1<<d
        if d:
            for a,b in zip(masks,signs):
                if b not in H:
                    count=sum(bin(x&a).count("1")%2 for x in V)
                    assert count in (0,1<<(d-1))
        # For band-one-zero W, restriction loses at most dim beta(H).
        bm=(1<<rng.randrange(t+1))-1
        W0={T(x) for x in range(1<<r) if T(x)&bm==0}
        U0=[x for x in range(1<<r) if T(x)&bm==0 and T(x,True)&bm==0]
        image={min(T(x,True)^h for h in H) for x in U0}
        lower=(len(W0).bit_length()-1)-(len(W0&H).bit_length()-1)-(len({h&bm for h in H}).bit_length()-1)
        assert len(image)>=1<<max(0,lower)
    print('2000 exact binary projection, section, half-fibre and band restriction checks')

if __name__=='__main__':
    check_actual()
    check_linear()
