"""Exact bounded harmonic-tree search and finite certificates. Python 3, SymPy."""
from functools import lru_cache
from math import comb, isqrt
from sympy import primerange, Poly, Symbol, gcd


def powersum(B, j):
    s = []
    for k in range(j + 1):
        s.append((B**(k+1) - sum(comb(k+1,i)*s[i] for i in range(k))) // (k+1))
    return s[j]


class Harmonic:
    def __init__(self, p):
        self.p = p

    @lru_cache(None)
    def prefix(self, K, j):
        p = self.p
        M = p**K
        a = [0]
        for r in range(1,p):
            a.append((a[-1] + pow(pow(r,-1,M),j+1,M)) % M)
        return a

    def units(self, n, K):
        p = self.p
        M = p**K
        B,r = divmod(n,p)
        return sum((-p)**j * (powersum(B,j)*self.prefix(K,j)[-1]
                   + B**j*self.prefix(K,j)[r]) for j in range(K)) % M

    def scaled(self,n,K):
        p = self.p
        c,t = 0,n
        while t >= p:
            c += 1
            t //= p
        return sum(p**(c-j)*self.units(n//p**j,K-c+j)
                   for j in range(c+1) if K-c+j>0) % p**K

    def hmod(self,n,k):
        p = self.p
        c,t = 0,n
        while t >= p:
            c += 1
            t //= p
        x = self.scaled(n,c+k)
        assert x % p**c == 0
        return x//p**c


def independent_checks():
    x = Symbol("x")
    count = 0
    for p in (5,7,11,43):
        H = Harmonic(p)
        for n in range(1,200):
            c,t = 0,n
            while t >= p:
                c += 1
                t //= p
            M = p**(c+3)
            r = 0
            for i in range(1,n+1):
                a,j = 0,i
                while j % p == 0:
                    a += 1
                    j //= p
                r = (r+p**(c-a)*pow(j,-1,M)) % M
            assert H.scaled(n,c+3)==r
            count += 1
        H.prefix.cache_clear()
    for p,d,u in [(11,7,1210),(43,29,62866)]:
        H=Harmonic(p)
        assert H.hmod(d,3)==u
        assert gcd(Poly(x**d-1,x,modulus=p),
                   Poly(sum(pow(i,-1,p)*x**i for i in range(1,d+1)),x,modulus=p)) == Poly(x-1,x,modulus=p)
        H.prefix.cache_clear()
    print(count,"direct checks, 2 gcd checks")


def search(P=1000,depth=5):
    checked, deep, total = 0,0,0
    found=[]
    for p in primerange(5,P+1):
        H=Harmonic(p)
        nodes=[k for k in range(1,p) if H.prefix(1,0)[k]==0]
        for lev in range(depth):
            new=[]
            for d in nodes:
                checked+=1
                a=H.hmod(d,3)
                if a%p**2==0:
                    deep+=1
                    if d%2 and d%p and isqrt(d)**2==d:
                        found.append((p,d,a))
                if lev+1<depth:
                    goal=-(a//p)%p
                    new.extend(d*p+r for r,v in enumerate(H.prefix(1,0)) if v==goal)
            nodes=new
            if not nodes:
                break
        H.prefix.cache_clear()
        total+=1
    print("primes",total,"positive nodes",checked,"deep",deep,"odd square hits",found)
    if (P,depth)==(1000,5):
        assert (total,checked,deep,found)==(166,2539,189,[])


if __name__=="__main__":
    independent_checks()
    search()
