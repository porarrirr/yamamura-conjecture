from math import gcd, isqrt, prod
from itertools import combinations


def factor(n):
    d = 2
    out = {}
    while d*d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0)+1
            n //= d
        d += 1
    if n > 1:
        out[n] = 1
    return out


def prime_trial(n):
    return n >= 2 and all(n%d for d in range(2,isqrt(n)+1))


def lucas(n, factors, a):
    assert prod(p**e for p,e in factors.items()) == n-1
    assert all(prime_trial(p) for p in factors)
    assert pow(a,n-1,n)==1
    assert all(gcd(pow(a,(n-1)//p,n)-1,n)==1 for p in factors)


def exact_order_2t2(p,t):
    f=2*t*t
    return pow(2,f,p)==1 and all(pow(2,f//r,p)!=1 for r in factor(f))


def cyclo_even_squarefree(s):
    fs=list(factor(s))
    assert s>1 and s%2 and prod(fs)==s
    num=den=1
    for k in range(len(fs)+1):
        for subset in combinations(fs,k):
            term=1 << (s//prod(subset))
            if k%2: den*=term+1
            else: num*=term+1
    value,r=divmod(num,den)
    assert r==0
    return value


def main():
    checks=nonprimitive=private=0
    for s in range(3,1002,2):
        fs=factor(s)
        if any(e!=1 for e in fs.values()): continue
        v=cyclo_even_squarefree(s)
        assert v%8==3 and isqrt(v)**2!=v
        p=max(fs); t=s//p
        # Every possible nonprimitive divisor is the largest prime,
        # occurring iff its order is 2t (and then to valuation one).
        g=gcd(v,s)
        expected=p if pow(2,2*t,p)==1 and all(pow(2,2*t//r,p)!=1 for r in factor(2*t)) else 1
        assert g==expected
        if g==p:
            assert v%p==0 and v%(p*p)!=0
            nonprimitive+=1
        else:
            private+=1
        checks+=1
    # Exhaustive progression candidates p<=1e6 with squarefree t>1.
    lim=1_000_000
    sieve=bytearray(b'\x01')*(lim+1); sieve[:2]=b'\x00\x00'
    for p in range(2,isqrt(lim)+1):
        if sieve[p]: sieve[p*p::p]=b'\x00'*((lim-p*p)//p+1)
    pairs=hits=0
    for t in range(3,isqrt((lim-1)//8)+1,2):
        if any(e!=1 for e in factor(t).values()): continue
        for p in range(1+8*t*t,lim+1,8*t*t):
            pairs+=1
            if not sieve[p] or not exact_order_2t2(p,t): continue
            assert p>t and pow(2,2*t,p)!=1
            # Nonprimitive at the lower index would require order 2t.
            assert all(r<p and (r-1)%p!=0 for r in factor(t))
            hits+=1
    for t,p,fac,a in [(7,4363953127297,{2:7,3:1,7:2,127:1,337:1,5419:1},5),(21,3529,{2:3,3:2,7:2},17)]:
        lucas(p,fac,a)
        assert p%8==1 and exact_order_2t2(p,t) and pow(2,2*t,p)!=1
        assert all(e==1 for e in factor(t).values()) and p>t
    v=cyclo_even_squarefree(21*3529)
    assert v%8==3 and gcd(v,21*3529)==1
    assert isqrt(v)**2!=v
    print(f'{checks} exact cyclotomic values; {nonprimitive} nonprimitive controls; {private} no-nonprimitive controls')
    print(f'{pairs} progression pairs; {hits} squarefree exceptional pairs resolved; two Lucas examples; exact s=74109 control ({v.bit_length()} bits)')


if __name__=='__main__': main()
