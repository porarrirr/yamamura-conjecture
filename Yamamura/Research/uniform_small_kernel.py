"""Finite independent checks; not a proof of the analytic estimates."""
from math import gcd, isqrt
from fractions import Fraction
import sympy as sp


def check_character_pairs(bound=401):
    count = 0
    for d in range(5, bound + 1, 4):
        if not sp.ntheory.primetest.is_square(d) and all(e == 1 for e in sp.factorint(d).values()):
            # For odd squarefree d all real characters modulo d are Jacobi
            # characters indexed by divisors c of d. Include the principal c=1.
            a_values = [a for a in range(1,d) if gcd(a,d)==1 and sp.jacobi_symbol(a,d)==-1]
            for c0 in sp.divisors(d):
                c=int(c0)
                assert any(c==1 or sp.jacobi_symbol(a,c)==-1 for a in a_values), (d,c)
                count += 1
    print('character pairs:',count)


def local_unit(D,p):
    z=Fraction(D)
    a,b=z.numerator,z.denominator
    v=0
    while a%p==0:
        a//=p; v+=1
    while b%p==0:
        b//=p; v-=1
    return v%2, pow(a*pow(b,-1,p)%p,(p-1)//2,p)


def check_disc(bound=65):
    x=sp.Symbol('x'); count=0; witnesses=0
    for n in range(5,bound+1,4):
        D=sp.discriminant(1+sum(x**k/k for k in range(1,n+1)),x)
        assert D!=0
        for p0 in sp.primerange(n//2+1,n+1):
            p=int(p0)
            assert local_unit(D,p)==local_unit(n,p),(n,p)
            count+=1
            witnesses+=local_unit(n,p)!=(0,1)
    print('exact discriminant comparisons:',count,'nonsquare witnesses:',witnesses)


def check_interval(bound=20000):
    # Test a much wider finite range of kernels than d <= n^delta.
    ps=list(map(int,sp.primerange(3,bound+1)))
    from bisect import bisect_right
    count=0; missing=[]
    for n in range(5,bound+1,4):
        t=isqrt(n)
        if t*t==n: continue
        d=1
        for p,e in sp.factorint(n).items():
            if e%2: d*=int(p)
        if d>isqrt(n): continue
        count+=1
        l,r=bisect_right(ps,n//2),bisect_right(ps,n)
        if not any(pow(d%p,(p-1)//2,p)==p-1 for p in ps[l:r]):
            missing.append((n,d))
    print('degrees with 1<d<=sqrt(n):',count,'missing:',missing)
    assert not missing


if __name__=='__main__':
    check_character_pairs()
    check_disc()
    check_interval()
