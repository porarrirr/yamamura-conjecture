import math
import sys
from functools import lru_cache
import sympy as s

x = s.symbols('x')
DATA = {
    25: ({5: [11, 5741, 169991, 19925611, 6642521, 149847742368010331],
          25: [401, 296251]}, [3, 109, 312408463]),
    27: ({3: [61, 57661421127739315849], 9: [37], 27: []},
         [521, 2789, 215087]),
}
WITNESSES = {
    (25, 5): (3, 1, 2), (25, 13): (23, 14, 17),
    (25, 17): (3, 1, 2), (25, 109): (13, 1, 8),
    (25, 401): (3, 1, 2), (25, 5741): (13, 5, 5),
    (25, 6642521): (3, 1, 2), (27, 3): (13, 6, 7),
    (27, 7): (11, 1, 2), (27, 11): (5, 2, 2),
    (27, 19): (11, 4, 8), (27, 23): (7, 1, 5),
    (27, 215087): (11, 3, 6),
}

@lru_cache(None)
def certify_prime(n):
    if n < 10**9:
        assert n >= 2 and all(n % k for k in range(2, math.isqrt(n)+1))
        return True
    fs = s.factorint(n-1)
    assert math.prod(q**e for q,e in fs.items()) == n-1
    assert all(certify_prime(int(q)) for q in fs)
    for a in range(2, 1000):
        if pow(a, n-1, n) == 1 and all(math.gcd(pow(a,(n-1)//int(q),n)-1,n)==1 for q in fs):
            return True
    raise AssertionError(('no Lucas certificate', n))

def witness(n, p):
    assert n % p and n >= p
    t = p
    while t*p <= n:
        t *= p
    b = n//t
    H = s.Poly(sum(pow(k,-1,p)*x**k for k in range(1,b+1)),x,modulus=p).monic()
    def red(a): return a.rem(H)
    one, zero = s.Poly(1,x,modulus=p), s.Poly(0,x,modulus=p)
    X = red(s.Poly(x,x,modulus=p))
    def join(a,b): return red(a[0]*b[0]), red(a[1]+a[0]*b[1])
    a,c,k = (one,zero),(X,one),n
    while k:
        if k&1: a=join(a,c)
        c=join(c,c); k//=2
    return b, n*int(H.resultant(a[1]))%p

def main(bound):
    residuals=[]
    for m,(layers, hprimes) in DATA.items():
        L=math.lcm(*range(1,m+1))
        H=sum(L//k*x**k for k in range(1,m+1))
        Y=int(H.subs(x,1))
        assert Y == math.prod(hprimes)
        all_primes=set(hprimes)
        full=1
        for d,primes in layers.items():
            N=int(s.resultant(s.cyclotomic_poly(d,x),H,x))
            assert N>0
            known=math.prod(primes)
            assert N%known==0
            C=N//known
            full*=N
            all_primes.update(primes)
            if C>1:
                assert pow(2,C-1,C)!=1
                residuals.append((m,d,C))
                print('residual',m,d,C,flush=True)
        assert full==int(s.resultant(sum(x**k for k in range(m)),H,x))
        if m==25:
            assert full%11==0 and full%121!=0
        for q in all_primes:
            certify_prime(q)
        for q in all_primes | set(s.primerange(3,m+1)):
            if m*q%4==1:
                p,b,r=WITNESSES[m,q]
                assert witness(m*q,p)==(b,r)
                assert pow(r,(p-1)//2,p)==p-1
        # Independently compare direct normalized polynomials for small degrees.
        for (mm,q),(p,b,r) in WITNESSES.items():
            if mm!=m or m*q>1000: continue
            n=m*q; t=p
            while t*p<=n:t*=p
            coeffs={}
            for k in range(1,n+1):
                u=k; power=1
                while u%p==0: u//=p;power*=p
                coeffs[k]=(t//power)*pow(u,-1,p)%p
            A=s.Poly(sum(v*x**k for k,v in coeffs.items()),x,modulus=p)
            G=s.Poly(sum(x**k for k in range(n)),x,modulus=p)
            direct=n*int(G.resultant(A))%p
            # Frobenius does not change the base-field residue; leading coeff even power.
            assert direct==r*pow(pow(b,-1,p),n-1,p)%p
    # Exact Eratosthenes sieve: every prime <= bound is tested against every residual.
    sieve=bytearray(b'\x01')*(bound+1);sieve[:2]=b'\0\0'
    for p in range(2,math.isqrt(bound)+1):
        if sieve[p]: sieve[p*p::p]=b'\0'*((bound-p*p)//p+1)
    count=0
    for p,flag in enumerate(sieve):
        if flag:
            count+=1
            assert all(C%p for _,_,C in residuals), ('new exceptional prime',p)
    print('PASS',count,'primes;',len(WITNESSES),'local certificates;',len(residuals),'composite residuals')

if __name__=='__main__':
    main(int(sys.argv[1]) if len(sys.argv)>1 else 10**8)
