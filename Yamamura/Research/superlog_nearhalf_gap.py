from math import log, isqrt
from sympy import primerange, isprime, Poly, symbols, resultant
from sympy.ntheory.modular import crt
import sys

def first_band(n, p):
    # Exact power comparisons: no floating-point logs of n.
    lo, hi = 0, n.bit_length()
    while lo+1<hi:
        mid=(lo+hi)//2
        if p**mid<=n: lo=mid
        else: hi=mid
    return n<2*p**lo

def construct(x, fixed=(3,5,7,11)):
    z=max(3,int(log(x)/10))
    y=int(x*log(log(x))/log(log(log(x))))
    primes=list(map(int,primerange(3,x+1)))
    residues={q:int(q<=z) for q in primes}; residues[2]=1
    remaining=set(range(3,y+1,4))
    for q in primes:
        a=residues[q]**2
        # CRT on k = 3 mod 4 and k = a mod q.
        k=a+q*((3-a)*pow(q,-1,4)%4)
        remaining.difference_update(range(k,y+1,4*q))
    pre=len(remaining)
    smooth=0
    while remaining:
        k=min(remaining)
        d=k
        for q in primes:
            if q>z: break
            while d%q==0: d//=q
        if d>1:
            # x<d<=y<x^2, so d is prime after small factors removed.
            assert d>x and isprime(d)
            q=d; a=0
        else:
            smooth+=1
            q=1+4*k*(y//(4*k)+1)
            while q in residues or not isprime(q): q+=4*k
            a=next(a for a in range(1,q) if a*a%q==k%q)
        assert q not in residues and a*a%q==k%q
        residues[q]=a
        remaining={j for j in remaining if (j-a*a)%q}
    mod=list(residues); r,M=map(int,crt(mod,[residues[q] for q in mod])); assert all(r%q==a for q,a in residues.items())
    Q=1
    while True:
        lo=isqrt((3*Q-1)//2)+1; hi=isqrt((7*Q-1)//4)
        s=lo+(r-lo)%M
        if lo>=M and s<=hi and all(first_band(s*s,p) for p in fixed): break
        Q*=2
    n=s*s
    assert s%2==1 and 2*n>=3*Q and 4*n<7*Q
    assert all(first_band(n,p) for p in fixed)
    cover={}
    for q,a in residues.items():
        if q==2: continue
        k=a*a%q; k+=q*((3-k)*pow(q,-1,4)%4)
        for j in range(k,y+1,4*q):
            if j>=3: cover.setdefault(j,q)
    for k in range(3,y+1,4):
        q=cover[k]; p=(n-k)//2
        assert p>q and p%q==0
    print(x,z,y,pre,smooth,len(residues),M.bit_length(), n.bit_length(),len(cover),flush=True)

def small_dyadic_check():
    # Independent integer resultants using coefficients reduced mod 8.
    X=symbols('X'); count=0
    for n in range(9,100,2):
        Q=1<<(n.bit_length()-1)
        if not 3*Q<=2*n or not 4*n<7*Q: continue
        A=0
        for k in range(1,n+1):
            t=k&-k
            A+=(Q//t*pow(k//t,-1,8)%8)*X**k
        G=sum(X**j for j in range(n))
        assert int(resultant(G,A,X))%8==1
        count+=1
    print('independent dyadic resultants',count,flush=True)

if __name__=='__main__':
    small_dyadic_check()
    print('x z Y initially_uncovered smooth_patches modulus_primes modulus_bits degree_bits verified_offsets')
    for x in map(int,sys.argv[1:] or [100,1000,10000]): construct(x)
