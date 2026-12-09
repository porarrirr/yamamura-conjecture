#!/usr/bin/env python3
"""Exact integer replay, plus independent finite-field quadratic controls."""
from math import gcd, isqrt
from sympy import jacobi_symbol, legendre_symbol, primerange, factorint, isprime, n_order

LIMIT = 20000

def make_w(jmax):
    w = [1, -1]
    for _ in range(2, jmax + 1):
        w.append(-5*w[-1]-16*w[-2])
    return w

def mul(a,b,p):
    t = -3*pow(2,-1,p)%p
    c = a[1]*b[1]
    return ((a[0]*b[0]-3*c)%p,(a[0]*b[1]+a[1]*b[0]+t*c)%p)

def alpha_power(n,p):
    a,b=(1,0),(0,1)
    while n:
        if n&1:a=mul(a,b,p)
        b=mul(b,b,p);n//=2
    return a

def character(n,p):
    a,b=alpha_power(n,p); a=(a-1)%p
    norm=(a*a-3*pow(2,-1,p)*a*b+3*b*b)%p
    return int(legendre_symbol(norm*2*pow(11,-1,p)%p,p))

def hard(n):
    q=1<<(n.bit_length()-1)
    return 3*q<=2*n and 4*n<7*q

def primes_of_small_integer(x):
    # Entire factorization is certified by trial division, not probabilistic primality.
    p=2
    while p*p<=x:
        if x%p==0:
            yield p
            while x%p==0:x//=p
        p=3 if p==2 else p+2
    if x>1:yield x

def main():
    w=make_w(max(LIMIT//2, 1000))
    # Compare the normalized odd-index Lucas sequence with its unnormalized recurrence
    # and with the norm-one trace recurrence; independent integer identities.
    v=[0,1]; t=[2,-5]
    for _ in range(2,2002):
        v.append(-3*v[-1]-12*v[-2]);t.append(-5*t[-1]-16*t[-2])
    for r in range(1,2002,2):
        j=(r-1)//2
        assert v[r]==3**j*w[j]
        assert t[r]-2*4**r==-13*w[j]**2
        if r>1 and r%5:
            assert jacobi_symbol(22,abs(w[j]))==(-1 if r%10 in (1,7) else 1)
    # Every possible p>max(k,13) for all square-compatible offsets <=LIMIT.
    # For e=1, p>k follows from the band. No upper bound on p is assumed.
    pairs=[];max_g=(0,0);offsets=0
    for k in range(6,LIMIT+1,2):
        if k%3==2:continue
        g=gcd(3**(k+3)-1,abs(w[(k-4)//2]));offsets+=1
        max_g=max(max_g,(g,k))
        for p in primes_of_small_integer(g):
            if p>max(k,13):
                pairs.append((k,p))
                n=3*p+k
                assert isqrt(n)**2!=n or legendre_symbol(-39,p)!=-1
    # Exact primitive candidate examples. All p have chi(22)=-1, and ratio order r.
    rows=[(7,71,35,10059,4),(11,241,120,451,2),(17,17341,4335,30039,2),
          (27,107,53,20079,4),(31,54311,27155,465,1),(37,73,12,10101,4),
          (37,2293,1146,999942020111,7),(37,296519,148259,45156285249437715,6)]
    for r,p,d,s,e in rows:
        assert isprime(p) and legendre_symbol(22,p)==-1
        assert w[(r-1)//2]%p==0 and alpha_power(r,p)[1]==0
        assert all(alpha_power(r//q,p)[1]!=0 for q in factorint(r))
        assert n_order(3,p)==d
        n=s*s;Q=p**e
        assert s%2 and n%r==0 and 3*Q<=n<4*Q and hard(n)
        assert pow(3,n,p)!=1 and character(n,p)==-1
    towers=[(3,107,75,35),(7,71,123,112),(11,241,54,47),
            (17,17341,107,62),(31,54311,24,15),(37,73,59,99)]
    for q,p,a,e in towers:
        n=q**(2*a);Q=p**e; t=1<<(n.bit_length()-1)
        assert 3*Q<n<4*Q and 3*t<2*n and 4*n<7*t
        assert character(n,p)==-1
    # Verify prime-power quotient signs and exact primitive extraction for small indices.
    quotient_checks=0
    for q in primerange(3,60):
        if q==5:continue
        b=1 if q%10 in (1,7) else 2 if q%10==9 else 3
        r=q**b
        if r>2*len(w)-1:continue
        x=abs(w[(r-1)//2]);y=abs(w[(r//q-1)//2]);assert x%y==0
        assert jacobi_symbol(22,x//y)==-1
        quotient_checks+=1
    # An odd square with negative candidate Jacobi sign but no actual ratio witness.
    assert jacobi_symbol(22,abs(w[40]))==-1
    # n=81: the only p>13 with 81/4<p^e<=81/3 is 23 (e=1).
    assert alpha_power(81,23)[1]!=0
    print('Lucas/trace identities',1001,'offsets',offsets,'max gcd (value,k)',max_g,'large prime pairs',pairs)
    print('primitive quotient checks',quotient_checks,'actual hard-quarter ratio witnesses',len(rows),'tower seeds',len(towers))
    print('n=81 obstruction, exact candidate sign -1 but no admissible ratio prime')

if __name__=='__main__':main()
