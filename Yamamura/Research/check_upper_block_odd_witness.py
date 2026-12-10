#!/usr/bin/env python3
"""Exact upper Legendre and concrete valuation certificates for Q3 anchors."""
from flint import fmpz_poly,nmod_poly
from sympy import divisors, factorint, isprime, n_order, primerange
from functools import lru_cache
from hashlib import sha256
from math import lcm, prod
import argparse
from flint import fmpz
from time import monotonic

@lru_cache(None)
def mold(d):
    return fmpz_poly.cyclotomic(d).coeffs()

def deg_band(n,p):
    Q,e=p,1
    while Q*p<=n:Q*=p;e+=1
    return e,n//Q

def norm_p(n,d,p,k,e):
    mod=p**k
    c=[0]*d
    c[0]=p**e %mod
    for v in range(max(0,e-k+1),e+1):
        pv,scale=p**v,p**(e-v)
        for i in range(1,n//pv+1):
            if i%p:c[pv*i%d]+=scale*pow(i,-1,mod)
    f=fmpz_poly([x%mod for x in c]); return int(fmpz_poly(mold(d)).resultant(f))%mod

def local_unit(n,d,p,e,k=1):
    while True:
        A=norm_p(n,d,p,k,e)
        if A:
            v=0
            while A%p==0:v+=1;A//=p
            return v,A%p
        k+=1

def modular_block(q,a):
    n=(a*q)**2
    Q=n.bit_length()-1
    assert 6*2**Q<=4*n<7*2**Q
    t=monotonic()
    ds=[a,a*a]
    orders={d:{r:int(n_order(r,d)) for r in range(1,d) if r%a} for d in ds}
    raw=[]
    for d in ds:
        e,_=deg_band(n,q);v,unit=local_unit(n,d,q,e)
        raw.append(pow(unit,(q-1)//2,q))
        print('angular at q',d,q,v,unit,raw[-1],flush=True)
    adjust=[1,1]
    support=[]
    for p0 in primerange(2,n//2+1):
        p=int(p0)
        if p in (2,q) or pow(p,(q-1)//2,q)!=q-1: continue
        e,b=deg_band(n,p)
        if b<2:continue
        for i,d in enumerate(ds):
            H=nmod_poly([0]+[pow(k,-1,p) for k in range(1,b+1)],p) if p==a or orders[d][p%d]<=b-1 else None
            if H is None: continue
            if p==a:
                y=nmod_poly([0,1],p)
                if H.gcd(y-1).degree()==0:continue
            else:
                C=nmod_poly([int(x)%p for x in mold(d)],p)
                if H.gcd(C).degree()==0:continue
            print('potential',d,p,e,b,flush=True)
            v,u=local_unit(n,d,p,e,k=2)
            assert v>0
            adjust[i]=adjust[i]*(-1)**v
            support.append((d,p,v))
            print('actual',d,p,v,u,'seconds',monotonic()-t,flush=True)
    upper=[raw[i]*adjust[i]%q for i in range(2)]
    print('upper characters',q,a,upper,'secs',monotonic()-t,flush=True)
    return upper,support



def concrete_2629():
    n=2629**2
    for p in (89,8537,840709):
        assert isprime(p) and n%p
        e,b=deg_band(n,p)
        H=nmod_poly([0]+[pow(i,-1,p) for i in range(1,b+1)],p)
        y=nmod_poly([0,1],p)
        for d in map(int,divisors(n)):
            if d in (1,11):
                continue
            if n_order(p,d)>b-1:
                continue
            primitive=H.gcd(y.pow_mod(d,H)-1)
            for ell in map(int,factorint(d)):
                common=primitive.gcd(y.pow_mod(d//ell,H)-1)
                primitive=primitive//common
            assert primitive==1, (p,d,primitive)
        # The normalized integer resultant has exactly one factor p.
        r=norm_p(n,11,p,2,e)
        assert r%p==0 and r!=0
        v_disc = 1 + (1-n)*e
        assert v_disc == {89:-20_734_919,8537:-6_911_639,840709:-6_911_639}[p]
        print(f"p={p}, e={e}, b={b}, normalized mod p^2={r}, rational valuation={v_disc}")


def whole_exact_235():
    n=235**2
    primes=list(map(int,primerange(2,n+1)))
    L=fmpz(1)
    for p in primes:
        Q,e=p,1
        while Q*p<=n:
            Q*=p;e+=1
        L*=Q
    cs=[fmpz(0)]*25
    cs[0]=L
    for k in range(1,n+1):
        assert L%k==0
        cs[k%25]+=L//k
    f=fmpz_poly(cs)
    primorial=fmpz(prod(primes))
    unit=[]
    for d in (5,25):
        R=abs(fmpz_poly(mold(d)).resultant(f))
        assert R
        U=R
        while (g:=U.gcd(primorial))!=1:
            U//=g
        assert U.gcd(primorial)==1
        u=int(U)
        sig=pow(u%47,23,47)
        assert R//U == {5:1111,25:1}[d]
        unit.append(sig)
        print(f"n={n} conductor={d} norm bits={R.bit_length()}, stripped={R//U}, "
                                f"upper char={sig}, sha256={sha256(u.to_bytes((u.bit_length()+7)//8,'big')).hexdigest()}")
    return unit


def fixed_band_progression():
    # The modulus M=4*T is fixed across the entire prime family.
    a,q=11,239
    b=a*a
    D=lcm(*range(1,b+1))
    H=fmpz_poly([0]+[D//i for i in range(1,b+1)])
    ts=[int(fmpz_poly(mold(d)).resultant(H)) for d in (a,b)]
    T=prod(ts)
    assert isprime(q) and q>b and T>0 and T.bit_length()==20_734
    char=[pow(t%q,(q-1)//2,q) for t in ts]
    assert char==[q-1,1]
    print(f"fixed progression q ≡ {q} mod 4*T (a={a}, T bits={T.bit_length()}), "
          f"block characters={char}, T sha256={sha256(T.to_bytes((T.bit_length()+7)//8,'big')).hexdigest()}")


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--whole-exact",action="store_true")
    args=parser.parse_args()
    assert modular_block(47,5)==([1,46],[(5,11,1)])
    assert modular_block(239,11)==([1,1],[(11,89,1),(11,8537,1),(11,840709,1)])
    concrete_2629()
    fixed_band_progression()
    if args.whole_exact:
        assert whole_exact_235()==[1,46]


if __name__=="__main__":
    main()
