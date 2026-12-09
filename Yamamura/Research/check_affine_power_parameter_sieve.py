#!/usr/bin/env python3
"""Exact finite controls for affine-power second-band sieve identities.
Does not test the asymptotic Weil, PNT, BV, BT or large-sieve estimates.
"""
from math import gcd, isqrt, comb, prod
from fractions import Fraction
from itertools import combinations


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def order(a, p):
    x = a % p
    k = 1
    while x != 1:
        x = x*a % p
        k += 1
    return k


def chi(a, p):
    v = pow(a % p, (p-1)//2, p)
    return -1 if v == p-1 else v


def components(p, q):
    o = order(2, p)
    b = o//q
    assert o % q == 0 and gcd(b,q) == 1
    a = b * pow(b, -1, q)
    h = pow(2, a, p)
    g = 2*pow(h, -1, p) % p
    assert order(h,p) == q and order(g,p) == b
    return g, h, b


def moment(p,q,h,u,d,R):
    f = [chi(3*(1+u*pow(h,t,p)),p) for t in range(q)]
    v = [sum(f[(pow(a,d,q)*t)%q] for a in range(1,R+1)) for t in range(q)]
    S = sum(f[pow(x,d,q)] for x in range(q))
    assert R*S == sum(v[pow(x,d,q)] for x in range(q))
    assert (R*S)**2 <= d*q*sum(y*y for y in v)
    correlations = [sum(f[pow(a,d,q)*t%q]*f[pow(b,d,q)*t%q] for t in range(q))
                    for a,b in combinations(range(1,R+1),2)]
    assert sum(y*y for y in v) == R*sum(y*y for y in f)+2*sum(correlations)
    zeros = sum(f[pow(x,d,q)]==0 for x in range(q))
    assert zeros <= d
    # Exact finite version of the moment bound with maximum actual correlation.
    B = max(map(abs,correlations),default=0)
    assert S*S*R <= d*q*(q+(R-1)*B)
    return zeros


def elementary(values,k):
    coeff=[Fraction(1)]+[Fraction(0)]*k
    for v in values:
        for i in range(k,0,-1): coeff[i]+=v*coeff[i-1]
    return coeff[k]


def concentration_controls():
    # Sampling without replacement versus sampling with replacement.
    controls=0
    for M in (9,20,100,20000):
        for positive in (True,False):
            vals=[Fraction(1 if positive else -1,2)]*(3*M//4)
            vals += [Fraction(-1 if positive else 1,2)]*(M-len(vals))
            mu=sum(vals)/M
            for k in (1,2,3,4):
                F=elementary(vals,k)/comb(M,k)
                assert abs(F-mu**k)<=Fraction(k*(k-1),M)
                tau=Fraction(1,5)
                if abs(mu)>=tau and Fraction(k*(k-1),M)<=tau**k/2:
                    assert abs(F)>=tau**k/2
                controls+=1
    # CRT orthogonality: distinct squarefree support sets are orthogonal,
    # and the squared norm of a product is the product of squared norms.
    qs=(3,5,7,11); P=prod(qs); k=2
    subsets=list(combinations(qs,k))
    gs={q:[Fraction(int(a%2==0),1)-Fraction((q+1)//2,q) for a in range(q)] for q in qs}
    vals=[[prod(gs[q][j%q] for q in ss) for j in range(P)] for ss in subsets]
    energy=Fraction(0)
    for i,ss in enumerate(subsets):
        norm=prod(sum(x*x for x in gs[q])/q for q in ss)
        assert sum(x*x for x in vals[i])==P*norm
        energy+=norm
        for v in vals[:i]: assert sum(x*y for x,y in zip(v,vals[i]))==0
    fs=[sum(v[j] for v in vals) for j in range(P)]
    assert sum(x*x for x in fs)==P*energy
    H=10000; D=max(prod(ss) for ss in subsets)
    assert sum(fs[j%P]**2 for j in range(H))<=(H+D*D)*energy
    return controls,len(subsets)


def main():
    pairs=[]
    for p in range(11,1600):
        if not is_prime(p): continue
        o=order(2,p)
        for q in range(11,o+1):
            if q*q>p and o%q==0 and is_prime(q):
                pairs.append((p,q))
                break
        if len(pairs)==30: break
    assert len(pairs)==30
    moments=crt=zeros=0
    for p,q in pairs:
        g,h,b=components(p,q)
        c=(p-1)//q
        assert b and c%b==0 and c<q
        for d in (2,4,6,8,10,12):
            for u in (1,2,3,p-1):
                zeros += moment(p,q,h,u,d, min(5,q-1)); moments+=1
            for A,B,C in ((1,1,0),(3,5,-17),(5,-2,9),(q,1,7),(1,q,4)):
                if A*B%q==0: continue
                for r in (0,1,2*c-1):
                    u=pow(g,A*A*pow(B*r+C,d,b),p) if b>1 else 1
                    hp=pow(h,A*A,p)
                    assert order(hp,p)==q
                    for j in range(q):
                        t=r+2*c*j
                        x=B*t+C
                        nmod=(A*A*pow(x,d,p-1))%(p-1)
                        assert pow(2,nmod,p)==u*pow(hp,pow(x,d,q),p)%p
                        crt+=1
    # Exact arithmetic large-sieve controls on affine progressions, using
    # small safe-prime moduli q and actual second-band character failure sets.
    safe=[(p,q) for p,q in pairs if p==2*q+1]
    assert len(safe)>=4
    H=10000; D=isqrt(H)
    large_sieve=0
    for d in (2,4,6):
        for subset in (safe[:4],safe[4:8]):
            if not subset: continue
            A,B,C=3,5,7
            residue=1; cofactor=2
            forbidden={}
            for p,q in subset:
                forbidden[q]={j for j in range(q) if chi(3*(1+pow(2,A*A*pow(B*(residue+2*cofactor*j)+C,d,p-1),p)),p)==-1}
            if any(len(v)==q for q,v in forbidden.items()): continue
            G=Fraction(1)
            mods=list(forbidden)
            for k in range(1,len(mods)+1):
                for ss in combinations(mods,k):
                    prod=1; weight=Fraction(1)
                    for q in ss:
                        prod*=q; w=len(forbidden[q]); weight*=Fraction(w,q-w)
                    if prod<=D: G+=weight
            survivors=sum(all(j%q not in forbidden[q] for q in mods) for j in range(H))
            assert survivors*G<=H+D*D
            large_sieve+=1
    assert large_sieve==6
    controls,products=concentration_controls()
    print(f'PASS: {len(pairs)} prime/order pairs, {moments} moments, {zeros} zeros, {crt} CRT checks, {large_sieve} finite large-sieve controls, {controls} symmetric-sampling controls, {products} orthogonal CRT products')

if __name__=='__main__': main()
