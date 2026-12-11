#!/usr/bin/env python3
"""Exact finite-log tail certificates below degree (Python, python-flint, SymPy)."""

from math import gcd
import resource
import sys
import time

import flint
from flint import fmpz_mod_poly_ctx, nmod_poly
import sympy as sp


# Prime, required divisor of the odd root s, forbidden divisor, representative
# root, p-power height, the exact unique deeper rows (second digit, root,
# third-digit unit at f=0).
DATA = (
    (59, 29, 1, 5479580015, 10,
     ((15,45,57),(23,16,25),(37,45,20),(49,15,43),(54,12,52))),
    (83, 41, 23, 3937321471, 9,
     ((6,37,45),(28,75,38),(42,31,45),(56,75,40),(59,9,45),(72,9,9))),
    (179, 89, 37, 32866893734671, 11,
     ((53,3,131),(64,3,42),(127,3,61),(143,60,115))),
    (419, 209, 3, 30799008911, 7,
     ((258,269,323),)),
    (443, 221, 5, 359053881807283, 10,
     ((55,318,239),(103,126,21),(432,126,190))),
)


def irreducible(f,p,x,one):
    n = int(f.degree())
    assert x.pow_mod(p**n,f)==x%f
    for ell in sp.factorint(n):
        assert (x.pow_mod(p**(n//ell),f)-x).gcd(f)==one


def eligible_factors(p,d,ban):
    x = nmod_poly([0,1],p)
    one = nmod_poly([1],p)
    L = nmod_poly([0]+[pow(j,-1,p) for j in range(1,p)],p)
    B = nmod_poly([0]+[pow(j,-2,p) for j in range(1,p)],p)
    lead, factors = L.factor()
    recon = lead*one
    eligible = []
    for G,mult in factors:
        irreducible(G,p,x,one)
        recon *= G**mult
        f = int(G.degree())
        if f==1:
            r = -int(G[0])%p
            if r<2 or pow(r,((p-1)//((p-1)&-(p-1))),p)!=1:
                continue
            assert pow(r,d,p)==1 and mult==2
            eligible.append(r)
        else:
            M = p**f-1
            if x.pow_mod(M//(M&-M),G)!=one:
                continue  # Even multiplicative order.
            assert ban>1 and M%ban==0
            while M%ban==0:
                M//=ban
            assert x.pow_mod(M,G)!=one  # The order is divisible by ban.
    assert recon==L and L.gcd(B)==x*(x-1)
    return sorted(eligible),len(factors)


def three_digit_rows(p,r):
    """All third-digit f=0 seeds, with stable height a>=3."""
    P = p*p
    M = P*p
    z = pow(r,P,M)
    assert z%p==r and pow(z,p,M)==z
    L = sum(pow(j,-1,M)*pow(z,j,M) for j in range(1,p))%M
    assert L%p==0
    L2 = sum(pow(j,-2,p)*pow(r,j,p) for j in range(1,p))%p
    middle_index_sum = r*pow(1-r,-1,p)%p
    # The split case of the O(p) three-digit formula, f=0.
    rows = [((1+p)*L-P*middle_index_sum*L2)%M]
    for e in range(1,p):
        rows.append((rows[-1]+p*pow(e,-1,P)*pow(z,1-e,P))%M)
    return rows

def literal_value(p,r,e,f,h):
    """Independent literal coefficient evaluations up to p^3-1."""
    M = p**h
    r = pow(r,p**(h-1),M)
    cutoff = M-1-(e if h==2 else p*e+f)
    ans,T = 0,1
    for j in range(1,cutoff+1):
        T=T*r%M
        a,u = h-1,j
        while u%p==0:
            a-=1
            u//=p
        ans=(ans+p**a*pow(u,-1,M)*T)%M
    return ans


def nonsplit_three_digit_checks():
    rows=0
    for p in (5,7,11,13,17,19,23):
        M=p**3
        H=nmod_poly([0]+[pow(j,-1,p) for j in range(1,p)],p)
        C=fmpz_mod_poly_ctx(M)
        x=C([0,1])
        L=C([0]+[pow(j,-1,M) for j in range(1,p)])
        L2=C([0]+[pow(j,-2,p) for j in range(1,p)])
        S=C([1]*p)
        T=C(list(range(p)))
        for G,_ in H.factor()[1]:
            r=int(G.degree())
            if r<2:
                continue
            F=C([int(G[j]) for j in range(r+1)])
            z=x.pow_mod(p**(2*r),F)
            w=z.pow_mod(p,F)
            v=w.pow_mod(p,F)
            tau=v.pow_mod(p,F)
            iz=z.pow_mod(p**r-2,F)
            iw=iz.pow_mod(p,F)
            base=(L.compose_mod(v,F) +
                  p*S.compose_mod(v,F)*L.compose_mod(w,F) -
                  p*p*T.compose_mod(v,F)*L2.compose_mod(w,F))%F
            coeff=[0]
            for j in range(1,M):
                q,u=p*p,j
                while u%p==0:
                    q//=p
                    u//=p
                coeff.append(q*pow(u,-1,M)%M)
            for e,f in ((0,0),(p//2,1),(1,p//2),(p-1,p-1)):
                Le=C([0]+[pow(j,-1,M) for j in range(1,e+1)])
                Lf=C([0]+[pow(j,-1,p) for j in range(1,f+1)])
                pred=(base + p*tau*Le.compose_mod(iw,F) +
                      p*p*tau*iz.pow_mod(p*e,F)*Lf.compose_mod(iz,F))%F
                direct=C(coeff[:M-p*e-f]).compose_mod(z,F)
                assert pred==direct
                rows+=1
    return rows


def square_q3(n):
    return 6*2**(n.bit_length()-1)<=4*n<7*2**(n.bit_length()-1)


def check(p,d,ban,s,a,want):
    assert sp.isprime(p) and (ban==1 or sp.isprime(ban))
    assert d%2==s%2==1 and s%d==0 and gcd(s,p*ban)==1
    roots,factors=eligible_factors(p,d,ban)
    by_root = {r:three_digit_rows(p,r) for r in roots}
    actual=[]
    P=p*p
    traces={r:-sum(pow(i,-2,p)*pow(r,i,p) for i in range(1,p))%p
            for r in roots}
    for e in range(p):
        small = [r for r in roots if by_root[r][e]%P==0]
        # Independent mod-p trace check for all reciprocal pairs and all e.
        for r in roots:
            ri=pow(r,-1,p)
            if e:
                traces[r]=(traces[r]+pow(e,-1,p)*(pow(r,e,p)+pow(r,1-e,p)))%p
            assert (by_root[r][e]//p+r*(by_root[ri][e]//p))%p==traces[r]
        if len(small)!=1:
            continue
        r,=small
        seed=by_root[r][e]
        unit=seed//P
        actual.append((e,r,unit))
        assert unit!=0  # f=0 is good for every reported box.
        units=[unit]
        term=pow(r,-e*p,p)
        for f in range(1,p):
            term=term*pow(r,-1,p)%p
            units.append((units[-1]+r*term*pow(f,-1,p))%p)
        assert (sum(v!=0 for v in units)>=(p-1)//2
                and all(x!=0 or y!=0 for x,y in zip(units,units[1:])))
    assert tuple(actual)==want
    e,r,u=want[0]
    n=s*s
    gap=p**(a+1)-n
    assert a>=3 and 1<=gap<=p**a and ((gap-1)//p**(a-2))==p*e and square_q3(n)
    assert sum(2 if by_root[r][e]%P==0 else 1 for r in roots)==len(roots)+1
    literal_pairs=0
    if p in (59,83):
        for z in roots:
            assert literal_value(p,z,e,0,3)==by_root[z][e]
            assert literal_value(p,z,e,0,2)==(by_root[z][e]%P)
            literal_pairs+=2
    print(f"p={p}, s={s}, N={n}: v_p(Disc)={len(roots)+1-a*(n-1)} "
          f"(normalized {len(roots)+1}); {len(want)} boxes",flush=True)
    return factors,literal_pairs


def wieferich_box():
    p,d,s,a,e = 3511,1755,533475406885216185,9,2256
    P=p*p
    assert sp.isprime(p) and pow(2,p-1,P)==1
    assert sp.n_order(2,p)==d and pow(2,-1,p)==1756
    assert s%2==1 and s%d==0 and s%p!=0
    n=s*s
    gap=p**(a+1)-n
    assert 1<=gap<=p**a and (gap-1)//p**(a-2)==p*e and square_q3(n)
    x=nmod_poly([0,1],p)
    L=nmod_poly([0]+[pow(j,-1,p) for j in range(1,p)],p)
    D=(x-1)*(x-2)*(x-1756)
    assert L.gcd(x.pow_mod(d*d,L)-1)==D
    assert L.gcd(x.pow_mod(n,L)-1)==D
    B=nmod_poly([0]+[pow(j,-2,p) for j in range(1,p)],p)
    assert B(2)==B(1756)==0
    U,V=(three_digit_rows(p,r) for r in (2,1756))
    assert (U[0]//p%p,V[0]//p%p)==(3409,51)
    assert U[e]//P==3500 and U[e]%P==0 and V[e]//p%p==2194
    assert [j for j,v in enumerate(U) if v%P==0]==[e]
    assert all(v%P for v in V)
    print(f"p={p}, s={s}, N={n}: v_p(Disc)={3-a*(n-1)} "
          "(normalized 3); Wieferich box",flush=True)


def main():
    t=time.monotonic()
    factors,literal=0,0
    for row in DATA:
        x,y=check(*row)
        factors+=x
        literal+=y
    wieferich_box()
    nonsplit=nonsplit_three_digit_checks()
    print(f"PASS: {factors} irreducible factors, {literal} split literal tail replays, {nonsplit} nonsplit replays, "
          f"{1+sum(len(v[-1]) for v in DATA)} boxes")
    print(f"Python {sys.version.split()[0]}, FLINT {flint.__version__}, SymPy {sp.__version__}; "
          f"{time.monotonic()-t:.2f}s, {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss} KiB")


if __name__=="__main__":
    main()
