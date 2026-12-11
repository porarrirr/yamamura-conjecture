"""Exact CRT masks for split and order-two prime-square probes."""
from math import gcd, isqrt, lcm

from flint import nmod_poly

from sympy import factorint, isprime, nextprime, primerange
from sympy.ntheory.modular import crt


def strict_q3(q):
    n = q*q
    K = n.bit_length()-1
    return 6*(1 << K) <= 4*n < 7*(1 << K)


def progression(K, extra=1):
    M0 = lcm(*range(1,K+2), extra)
    # The existence within fixed multiples of K for sufficiently
    # large K follows from the PNT in the fixed progression 1 mod 8.
    a = int(nextprime(K+1))
    while a % 8 != 1 or M0 % a == 0:
        a = int(nextprime(a))
    b = int(nextprime(max(a,2*(K+1))))
    while M0 % b == 0:
        b = int(nextprime(b))
    roots = [u for u in range(1,a) if (2*u*u-1) % a == 0]
    assert len(roots) == 2
    R,M = crt([M0,a,b],[-1,min(roots),-pow(2,-1,b)])
    return int(R),int(M),M0,a,b


def certificate(K,q,extra=1):
    R,M,M0,a,b = progression(K,extra)
    assert q < 2**64 and isprime(q) and strict_q3(q) and q % M == R
    assert q > max(b,K+2) and q % 24 == 23 and (q-1) % 4 == 2
    assert gcd(q-1,lcm(*range(1,K+2))) == 2
    # Each row lists a proper divisor in the four actual cosets.
    n=q*q
    rows=[]
    for k in range(2,K+1,2):
        divisors = (k+1, a if k==2 else k-1,
                    b if k==2 else k-1,k+1)
        numbers = (k*n+1,k*n-1,k*q+1,k*q-1)
        for d,p in zip(divisors,numbers):
            assert 1 < d < p and p % d == 0
            rows.append((p,d))
    # Independently check roughness rather than factor the huge q−1.
    assert all((q-1)%p != 0 for p in primerange(3,K+2))
    return len(rows),a,b


def find(K):
    R,M,*_ = progression(K)
    for i in range(1,10000):
        q = R+i*M
        if strict_q3(q) and q < 2**64 and isprime(q):
            return q
    raise AssertionError(K)


def ceil_sqrt(n):
    return isqrt(n-1)+1


def digit(n,p):
    pe=1
    while pe*p<=n:
        pe *= p
    return n//pe


def common_cell(j, ps):
    low,high = 3*(1 << (j-1)),7*(1 << (j-2))
    lo,hi = ceil_sqrt(low),ceil_sqrt(high)-1
    cuts={lo,hi+1}
    for p in ps:
        pe=1
        while pe<=hi*hi:
            for a in range(1,p+1):
                z=ceil_sqrt(a*pe)
                if lo<z<=hi:
                    cuts.add(z)
            pe *= p
    c=sorted(cuts)
    return max(zip(c,c[1:]),key=lambda x:x[1]-x[0])


def joint_certificate(K,j,ps):
    lo,hi=common_cell(j,ps)
    extra=2
    polynomials={}
    for p in ps:
        b=digit(lo*lo,p)
        assert digit((hi-1)**2,p)==b
        H=nmod_poly([0]+[pow(t,-1,p) for t in range(1,b+1)],p)
        extra=lcm(extra,p,p-1)
        for factor,_ in H.factor()[1]:
            if factor(0)!=0:
                extra=lcm(extra,p**factor.degree()-1)
        polynomials[p]=H
    R,M,*_=progression(K,extra)
    start=(lo-R+M-1)//M
    for u in range(start,min((hi-R-1)//M+1,start+3000)):
        q=R+u*M
        if q < 2**64 and isprime(q):
            break
    else:
        return None
    n=q*q
    rows,_,_=certificate(K,q,extra)
    for p,H in polynomials.items():
        x=nmod_poly([0,1],p)
        G=(pow(x,n,H*(x-1))-1)//(x-1)
        assert H.resultant(G)==1
    return q,rows,j,M.bit_length(),[(p,digit(n,p)) for p in ps]

def main():
    count=0
    for K in (8,12,16,20,24,28):
        q=find(K)
        rows,a,b=certificate(K,q)
        print(K,q,(q*q).bit_length()-1,a,b,rows)
        count+=rows
    # Disabling the auxiliary guards really can leave primes.
    K=8
    M0=progression(K)[2]
    examples=[None,None]
    for t in range(1,2000):
        q=t*M0-1
        if not (isprime(q) and strict_q3(q)):
            continue
        for j,p in enumerate((2*q*q-1,2*q+1)):
            if examples[j] is None and isprime(p):
                examples[j]=(q,p)
        if all(examples):
            break
    assert all(examples)
    print(count,"proper-divisor certificates; unguarded controls",examples)
    for K,ps in [(8,(3,5,7)),(16,(3,5,7,11))]:
        for j in range(74,123):
            result=joint_certificate(K,j,ps)
            if result is not None:
                q=result[0]
                factors=factorint((q-1)//2)
                assert all(int(l)**6 > q for l in factors)
                print("joint",K,result,"odd factors of q-1",factors)
                break
        else:
            raise AssertionError(K)


if __name__=="__main__":
    main()
