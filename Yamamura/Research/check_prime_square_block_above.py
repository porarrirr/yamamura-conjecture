#!/usr/bin/env python3
"""Exact above-degree odd-support rank on complete strict-Q3 prime-square blocks."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from math import gcd, isqrt
import json
from subprocess import check_output
from pathlib import Path
from flint import fmpz, fmpz_mod_poly_ctx, nmod_poly
from sympy import primerange, primitive_root, divisors

def prime(p):
    return p>=2 and fmpz(p).is_prime()

def leading(n,p):
    P=p
    while P*p<=n:
        P*=p
    return n//P

def norm_choices(q):
    """(h, a, lift) for every residue of odd order modulo q."""
    u=q-1
    while u%2==0:
        u//=2
    g=int(primitive_root(q))
    for h in divisors(u):
        gen=pow(g,(q-1)//h,q)
        a=1
        for j in range(h):
            if gcd(j,h)==1:
                aq=pow(a,h,q*q)
                assert (aq-1)%q==0
                y=a+q*(-((aq-1)//q)*pow(h*pow(a,h-1,q),-1,q)%q)
                assert pow(y,h,q*q)==1
                yield h,a,y
            a=a*gen%q
        assert a==1

def shortlist(q):
    n=q*q
    for h,a,y in norm_choices(q):
        # p(h+1)<=n and p>=h+2 are necessary for both packets.
        cap=n//(h+1)
        lo=max(3,h+2)
        if y<=cap and y>=lo:
            if prime(y):
                b=leading(n,y)
                if h<b:
                    yield y,b,2
        for p in range(a+max(0,(lo-a+q-1)//q)*q,cap+1,q):
            if prime(p):
                b=leading(n,p)
                if h<b:
                    yield p,b,1

@lru_cache(maxsize=16)
def get_poly(b,p):
    v=[0,1]+[0]*(b-1)
    for i in range(2,b+1):
        v[i]=(-(p//i)*v[p%i])%p
    assert v[b]*b%p==1
    return nmod_poly(v[1:],p)

def harmonic_hit(q,p,b,j):
    n=q*q
    if b==2:
        a=p-2
        return pow(a,q if j==1 else n,p)==1 and pow(a,1 if j==1 else q,p)!=1
    P=get_poly(b,p)
    x=nmod_poly([0,1],p)
    L=P.gcd(nmod_poly([p-1]+[0]*(q-1)+[1],p)) if b>=1024 else P.gcd(x.pow_mod(q,P)-1)
    if j==1:
        return L.degree()>(1 if L(1)==0 else 0)
    H=P.gcd(x.pow_mod(n,P)-1)
    return H.degree()>L.degree()

def lower_and_upper(q):
    low=[set(),set()]
    checks=[0,0]
    for p,b,j in shortlist(q):
        checks[j-1]+=1
        if harmonic_hit(q,p,b,j):
            low[j-1].add(p)
    return [sorted(s) for s in low],checks

def chi(a,p):
    v=pow(a%p,(p-1)//2,p)
    assert v in (0,1,p-1)
    return 0 if v==0 else 1 if v==1 else -1

def signs(q,p):
    a=p-2
    x=pow(a,q,p)
    y=pow(x,q,p)
    ca,cx,cy=chi(a-1,p),chi(x-1,p),chi(y-1,p)
    return ca*cx,cx*cy

def dual_rows(q,lows):
    n=q*q
    probes=[]
    all_lows=sorted(set(lows[0]+lows[1]))
    for p in range((5*n//12)|1,n//2+1,2):
        if p in all_lows or not prime(p):
            continue
        su,sv=signs(q,p)
        if (p-1)%4!=2 or su*sv==0:
            continue
        assert 2*p<=n<3*p and p*p>n
        probes.append([p,int(su<0),int(sv<0)])
        if len(probes)==24:
            break
    if len(probes)<2:
        return []
    # A column of the character table is a probe, whose bits encode all
    # low-prime fingerprints followed by the two true packet characters.
    # Row-reduce with probe masks attached; solve two standard basis systems.
    m=len(all_lows)
    basis={}
    for i,(p,u,v) in enumerate(probes):
        value=(u<<m)|(v<<(m+1))
        value|=sum((chi(r,p)<0)<<j for j,r in enumerate(all_lows))
        mask=1<<i
        while value:
            j=value.bit_length()-1
            if j not in basis:
                basis[j]=(value,mask)
                break
            W,T=basis[j]
            value^=W
            mask^=T
    out=[]
    for z in (1,2,3):
        x=z<<m
        mask=0
        while x:
            j=x.bit_length()-1
            if j not in basis:
                break
            y,w=basis[j]
            x^=y
            mask^=w
        if x:
            continue
        row=[p for j,(p,_,_) in enumerate(probes) if mask>>j&1]
        assert all(sum(chi(r,p)<0 for p in row)%2==0 for r in all_lows)
        assert tuple(sum(signs(q,p)[j]<0 for p in row)%2 for j in range(2))==(z&1,z>>1)
        out.append([z,row])
    return out

def block(k):
    n=1<<k
    return [int(q) for q in primerange(isqrt((6*n-1)//4)+1,isqrt((7*n-1)//4)+1)]

def run_one(q):
    lows,checks=lower_and_upper(q)
    return [q,checks,lows,dual_rows(q,lows)]

def direct_controls():
    from sympy import n_order
    counts=[0,0]
    for q in (5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,67,71,73,79,83):
        n=q*q
        lows=[set(),set()]
        for p in primerange(3,n+1):
            if p==q:
                continue
            b=leading(n,p)
            for j in (1,2):
                f=int(n_order(p,q**j))
                if f%2==0 or f>=b:
                    continue
                # Direct polynomial factorization, not the torsion-gcd test.
                P=get_poly(b,p)
                x=nmod_poly([0,1],p)
                for a,e in P.factor()[1]:
                    if a.degree()==f and x.pow_mod(q**j,a)==1 and x.pow_mod(q**(j-1),a)!=1:
                        lows[j-1].add(p)
                    counts[j-1]+=1
        assert lower_and_upper(q)[0]==[sorted(x) for x in lows]
    print("independent direct prime/factor controls",counts,flush=True)

def lower_fold(q,mod):
    """D'(a/q)/(q D(a/q)) sums the q disjoint reciprocals in residue a."""
    C=fmpz_mod_poly_ctx(mod)
    X=C.gen()
    level=[X+j for j in range(q)]
    while len(level)>1:
        level=[level[i]*level[i+1] if i+1<len(level) else level[i]
               for i in range(0,len(level),2)]
    D=level[0]
    invq=pow(q,-1,mod)
    at=[a*invq%mod for a in range(1,q+1)]
    values=D.multipoint_evaluate(at)
    deriv=D.derivative().multipoint_evaluate(at)
    pref=[1]
    for v in values:
        pref.append(pref[-1]*int(v)%mod)
    scale=pow(pref[-1],-1,mod)*invq%mod
    c=[0]*(q+1)
    for j in range(q-1,-1,-1):
        c[j+1]=int(deriv[j])*scale*pref[j]%mod
        scale=scale*int(values[j])%mod
    return C([1+c[q],*c[1:q]])

def explicit_replay(binary):
    cases=(
        (227,108961,2860,8865396703,5904487629),
        (331,275393,19739,67834548106,42905954007),
        (1277,2068741,101957,1519231773832,931618203271),
        (1783,3344909,2560500,2933350612231,5997227832278),
        (7193,55716979,13054069,518370281821797,1945636460944168),
        (7451,58609567,50441,1833888662715081,74005889983931),
    )
    for q,p,r,R,v in cases:
        n=q*q
        assert prime(q) and prime(p) and p>n and (p-1)%q==0 and (p-1)%n!=0
        T=1<<(n.bit_length()-1)
        assert 6*T<=4*n<7*T
        mod=p*p
        assert r!=1 and R%p==r and pow(R,q,mod)==1 and v%p==0 and 0<v<mod
        L=lower_fold(q,mod)
        P=fmpz_mod_poly_ctx(p)(list(map(int,L.coeffs())))
        assert P.gcd(P.context()([1]*q))==P.context()([-r,1])
        assert int(L(R))==v
        C0=nmod_poly([q]+[pow(j,-1,p) for j in range(1,q+1)],p)
        assert C0.gcd(nmod_poly([1]*q,p)).degree()==0
        if binary:
            vals=list(map(int,check_output([binary,str(q),str(p),str(R)]).split()))
            assert vals[0]==v and vals[1:]==[int(L[j]) for j in range(q)]
        print("explicit full valuation-one",q,p,r,R,v,flush=True)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--block",type=int,default=25)
    ap.add_argument("--jobs",type=int,default=4)
    ap.add_argument("--output")
    ap.add_argument("--resume-log")
    ap.add_argument("--controls",action="store_true")
    ap.add_argument("--explicit-only",action="store_true")
    ap.add_argument("--dense-binary")
    a=ap.parse_args()
    if a.explicit_only:
        explicit_replay(a.dense_binary)
        return
    if a.controls:
        direct_controls()
    roots=block(a.block)
    lo,hi=roots[0],roots[-1]
    assert roots==[x for x in range(lo,hi+1) if prime(x)]
    done={}
    if a.resume_log:
        for line in Path(a.resume_log).read_text(encoding="utf-8").splitlines():
            if line.startswith("[") and line.endswith("]"):
                r=json.loads(line)
                assert r[0] in roots and r[0] not in done
                done[r[0]]=r
        print("resuming exact rows:",len(done),flush=True)
    with ProcessPoolExecutor(max_workers=a.jobs) as pool:
        for r in pool.map(run_one,[q for q in roots if q not in done]):
            done[r[0]]=r
            print(r,flush=True)
    rows=[done[q] for q in roots]
    if a.block==25:
        assert len(rows)==62 and all(len(r[3])==3 for r in rows)
        assert [sum(r[1][j] for r in rows) for j in range(2)]==[138832,17]
        assert [sum(len(r[2][j]) for r in rows) for j in range(2)]==[34,0]
    for q,_,low,ds in rows:
        assert prime(q)
        for mask,ps in ds:
            assert all(prime(p) for p in ps)
            assert all(sum(chi(x,p)<0 for p in ps)%2==0 for x in low[0]+low[1])
            assert tuple(sum(signs(q,p)[j]<0 for p in ps)%2 for j in range(2))==(mask&1,mask>>1)
    print("totals",a.block,len(rows),[sum(r[1][j] for r in rows) for j in range(2)],
          [sum(len(r[2][j]) for r in rows) for j in range(2)],
          [r[0] for r in rows if len(r[3])<3],flush=True)
    if a.output:
        with open(a.output,"w",encoding="utf-8") as f:
            json.dump(rows,f,separators=(",",":"))

if __name__=="__main__":
    main()
