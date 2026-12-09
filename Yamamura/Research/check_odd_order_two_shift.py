#!/usr/bin/env python3
"""Exact finite controls for odd-order two-shift character candidates."""
import sympy as S
from math import gcd
from collections import Counter

def eligible(r):
    f = S.factorint(r)
    sf = all(a == 1 for a in f.values())
    special = len(f)==1 and next(iter(f)) % 4 == 3
    return sf != special  # parity of the two negative characters

def cyclo(r):
    a,b=1,1
    for d in S.divisors(r):
        mu=int(S.mobius(r//d))
        if mu==1:a*=2**d-1
        elif mu==-1:b*=2**d-1
    assert a%b==0
    return a//b

def primitive_part(r,B):
    P=int(max(S.factorint(r)))
    a=int(S.factorint(r)[P]); m=r//P**a
    E=P if pow(2,m,P)==1 and int(S.n_order(2,P))==m else 1
    assert B%E==0 and (E==1 or B%(P*P)!=0)
    return B//E,E

def hard(n):
    Q=1<<(n.bit_length()-1)
    return 3*Q<=2*n and 4*n<7*Q

def band(n,p):
    q=p;e=1
    while 2*q<=n:
        if n<3*q:return e
        q*=p;e+=1
    return 0

def explicit_full_resultant(n,p,e):
    x=S.Symbol('x');q=p**e
    # actual coefficient reduction of qF_n, not just the small band polynomial
    a=[0]*(n+1)
    for k in range(1,n+1):
        z=k;v=0
        while z%p==0:z//=p;v+=1
        a[n-k]=pow(p,e-v,p)*pow(z,-1,p)%p
    f=S.Poly.from_list(a,x,modulus=p)
    G=S.Poly.from_list([1]*n,x,modulus=p)
    got=int(G.resultant(f))%p
    want=(pow(2,n,p)+1)*pow(3,-1,p)*pow(pow(2,n-1,p),-1,p)%p
    assert got==want and pow(got,(p-1)//2,p)==p-1

def main():
    # Exact full Jacobi identity for all odd indices through 1001.
    counts=Counter(); examples={}
    for r in range(3,1002,2):
        B=cyclo(r); P,E=primitive_part(r,B)
        assert gcd(B,15)==1
        assert int(S.jacobi_symbol(15,B))==(-1 if eligible(r) else 1)
        assert int(S.jacobi_symbol(15,P))==int(S.jacobi_symbol(15,B))*int(S.jacobi_symbol(15,E))
        counts['Jacobi indices']+=1
        counts['nonprimitive corrections']+=E!=1
        # independently factor small indices and verify exact orders/valuation
        if r<=121:
            for p,a in S.factorint(B).items():
                assert (int(S.n_order(2,p))==r)==(p!=E)
                if p==E:assert a==1
            counts['complete factorizations']+=1
    # Check the guaranteed existence statement by an exact sign certificate,
    # without constructing large cyclotomic integers: only eligible r and E.
    for s in range(3,10002,2):
        n=s*s
        for N in (n-2,n+2):
            f=S.factorint(N)
            if len(f)==1 and next(iter(f.values()))==1:continue
            # explicit construction from proof, at most two tested indices
            qs=list(map(int,f)); one=next((q for q in qs if q%4==1),None)
            rep=next((q for q in qs if f[q]>=2),None)
            if one is not None:rs=[one]
            elif rep is not None:rs=[rep**2]
            else:
                assert len(qs)>=3
                qs.sort();rs=[qs[0]*qs[-1],qs[1]*qs[-1]]
            good=False
            for r in rs:
                assert N%r==0 and eligible(r)
                P=max(S.factorint(r)); m=r//P**S.factorint(r)[P]
                E=int(P) if pow(2,int(m),int(P))==1 and int(S.n_order(2,P))==m else 1
                if S.jacobi_symbol(15,E)==1:good=True
            assert good
            counts['composite shifts certified']+=1
    # All prime p<=200000, all admissible powers and odd roots <=100000.
    # Restrict to actual odd exact orders r eligible, check via Euler criterion.
    covered=set();hard_roots=set(); repeat_roots=set(); total=Counter()
    for p in S.primerange(7,200001):
        if pow(15,(p-1)//2,p)!=p-1:continue
        r=int(S.n_order(2,p))
        if r%2==0 or not eligible(r):continue
        f=S.factorint(r); repeat=len(f)==1 and next(iter(f.values()))>=2
        q=p;e=1
        while 2*q<=100000**2:
            from math import isqrt
            lo=isqrt(2*q-1)+1;hi=min(99999,isqrt(3*q-1))
            # Exact square congruences by modular roots, not scanning whole interval.
            for target in (2,-2):
                for a in S.sqrt_mod(target,r,all_roots=True):
                    a=int(a); start=lo+(a-lo)%r
                    if start%2==0:start+=r
                    for s in range(start,hi+1,2*r):
                        n=s*s
                        assert (n-target)%r==0 and band(n,p)==e
                        u=(pow(2,n,p)+1)*pow(3,-1,p)%p
                        assert pow(u,(p-1)//2,p)==p-1
                        total['triples']+=1;total['ramified']+=n%p==0
                        covered.add(s)
                        if hard(n):hard_roots.add(s)
                        if repeat:
                            repeat_roots.add(s);total['repeated-order triples']+=1
                            if hard(n):total['repeated-order hard triples']+=1
                        key=(target,repeat,hard(n))
                        if key not in examples or n<examples[key][0]:examples[key]=(n,p,r,e)
            q*=p;e+=1
    for (n,p,r,e) in examples.values():
        if n<=1500:
            explicit_full_resultant(n,p,e);counts['full degree resultant controls']+=1
    # An exact obstruction to this entire restricted family, no search cutoff.
    n=49
    rs=[r for N in (n-2,n+2) for r in S.divisors(N) if r>1 and eligible(r)]
    assert rs==[17,51] and all(2*r+1>n//2 for r in rs)
    assert band(n,19)==1 and pow((pow(2,n,19)+1)*pow(3,-1,19)%19,9,19)==18
    print('versions',S.__version__)
    print(dict(counts));print(dict(total))
    print('distinct roots',len(covered),'hard roots',len(hard_roots),'repeated-order roots',len(repeat_roots))
    print('examples',examples)
    print('n=49 restricted obstruction:',rs)

if __name__=='__main__':main()
