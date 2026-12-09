"""Exact standalone replay, Python standard library only."""
from functools import lru_cache
from fractions import Fraction
from math import comb, gcd, isqrt, prod

# Pocklington bases and certified prime divisors of N-1.
ROWS = """
366533551 6 2 3 5 67 12157
12644220593 3 2 3271 241597
281864588079748181323 3 2 3 17 29 139 54217 12644220593
6198769702201342325166664078381 2 2 3 5 366533551 281864588079748181323
140296767067462385248181758419325329763 2 2 3 7 67 383 6198769702201342325166664078381
3110651 2 2 5 62213
5006069 2 2 71 17627
4949143 6 2 3 11 17 401
19796573 2 2 4949143
86867441510293 2 2 3 121889 19796573
26944384561449367965569 6 2 7 11 2861 86867441510293
45658337414758411992375293261 2 2 5 193 439 26944384561449367965569
3615743 5 2 13 139067
106015751 14 2 5 41 10343
1020667 2 2 3 170111
22077941 2 2 5 113 9769
23157287 5 2 829 13967
27649800679 3 2 3 199 23157287
702083738841169 14 2 3 23 27649800679
30061532271200771680373 2 2 11 251 3877 702083738841169
8028075716879903632851071035307329 13 2 3 7 22077941 30061532271200771680373
10945182029153565160089350748875658206996051013021439 3 2 3 47 59 137 229 853 1020667 8028075716879903632851071035307329
5355107 2 2 383 6991
40146193 5 2 3 30977
1261177 10 2 3 7 7507
137039171 2 2 5 2273 6029
201562549 2 2 3 11 317 4817
6698996796769 22 2 3 17 131 541 3407
3438776323 3 2 3 23 139 19919
2307982872049973 2 2 13 12907 3438776323
502729369534587484178536424952769571 2 2 5 79 521 6698996796769 2307982872049973
41375632571435619122861904846462841232443 14 2 3 11 29 43 502729369534587484178536424952769571
11530954013595413823011022769277064657070141773994116447622898153 3 2 3 1261177 137039171 201562549 41375632571435619122861904846462841232443
"""
CERT = {}
for row in ROWS.strip().splitlines():
    n, a, *qs = map(int, row.split())
    CERT[n] = a, qs

@lru_cache(None)
def prime(n):
    if n < 10**6:
        assert n >= 2 and all(n % d for d in range(2, isqrt(n)+1))
        return
    a, qs = CERT[n]
    r = n-1
    for q in qs:
        assert q < n and r % q == 0
        prime(q)
        while r % q == 0:
            r //= q
        assert gcd(pow(a, (n-1)//q, n)-1, n) == 1
    assert ((n-1)//r)**2 > n and pow(a,n-1,n)==1

def complete_tree(p, count, levels):
    @lru_cache(None)
    def hmod(n,K):
        if n==0:
            return 0
        M=p**K
        B,r=divmod(n,p)
        sums=[]
        for j in range(K):
            sums.append((B**(j+1)-sum(comb(j+1,i)*sums[i] for i in range(j)))//(j+1))
        U=0
        for j in range(K):
            c=sum(pow(i,-j-1,M) for i in range(1,p))
            d=sum(pow(i,-j-1,M) for i in range(1,r+1))
            U+=(-p)**j*(c*sums[j]+d*B**j)
        h=0
        t=B
        while t:
            h+=1
            t//=p
        return (p**h*U+(hmod(B,K) if B else 0))%M

    def residue(n):
        h=0
        t=n
        while t>=p:
            h+=1
            t//=p
        x=hmod(n,h+2)
        assert x%p**h==0
        return x//p**h

    cur=[i for i in range(1,p) if hmod(i,1)==0]
    nodes=[]
    depth=0
    while cur:
        depth+=1
        nodes+=cur
        assert len(nodes)<=count
        nxt=[]
        for a in cur:
            v=residue(a)
            assert v%p==0
            nxt.extend(p*a+r for r in range(p) if (v//p+hmod(r,1))%p==0)
        cur=nxt
    assert len(nodes)==count and depth==levels
    for m in nodes:
        if m%p and m%4==p%4:
            assert residue(m) not in (0,p*(p-1))
    return len(nodes)

DATA = {
103: ([659,1637,140296767067462385248181758419325329763],3539),
107: ([114713,3110651,5006069,45658337414758411992375293261],3821),
151: ([3615743,106015751,10945182029153565160089350748875658206996051013021439],7603),
179: ([5355107,40146193,11530954013595413823011022769277064657070141773994116447622898153],10687),
}
for p,(qs,l) in DATA.items():
    prime(p)
    prime(l)
    H=sum((Fraction(1,k) for k in range(1,p+1)),Fraction(0))
    assert prod(qs)==H.numerator
    for q in qs:
        prime(q)
        if q%4==3 and pow(q,(p-1)//2,p)==p-1:
            assert (H.numerator+q*H.denominator)%(q*q)!=0
    n=p*p
    assert 2*l<=n<3*l and n%l!=0
    u=n*(pow(2,n,l)+1)*pow(3,-1,l)%l
    assert pow(u,(l-1)//2,l)==l-1

total=0
for p,c,d in [(103,63,13),(107,3,2),(151,7,3),(179,3,2),(89,7,3),(113,3,2),(149,3,2),(157,3,2),(193,3,2)]:
    prime(p)
    total+=complete_tree(p,c,d)
assert total==95
print("PASS",total,"harmonic nodes;",prime.cache_info().misses,"prime certificates")
