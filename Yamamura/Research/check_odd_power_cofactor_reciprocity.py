"""Exact finite certificates for odd-power cofactor reciprocity. Python >=3.9."""
from fractions import Fraction
from functools import lru_cache
from math import comb, gcd, isqrt, prod
FACTORS = {
 103:{659:1,1637:1,140296767067462385248181758419325329763:1},
 107:{114713:1,3110651:1,5006069:1,45658337414758411992375293261:1},
 151:{3615743:1,106015751:1,10945182029153565160089350748875658206996051013021439:1},
 179:{5355107:1,40146193:1,11530954013595413823011022769277064657070141773994116447622898153:1}}
CERTS = {
1020667:(2,{2:1,3:1,170111:1}),
1261177:(10,{2:3,3:1,7:1,7507:1}),
3110651:(2,{2:1,5:2,62213:1}),
3615743:(5,{2:1,13:1,139067:1}),
4949143:(6,{2:1,3:1,11:2,17:1,401:1}),
5006069:(2,{2:2,71:1,17627:1}),
5355107:(2,{2:1,383:1,6991:1}),
19796573:(2,{2:2,4949143:1}),
22077941:(2,{2:2,5:1,113:1,9769:1}),
23157287:(5,{2:1,829:1,13967:1}),
40146193:(5,{2:4,3:4,30977:1}),
106015751:(14,{2:1,5:3,41:1,10343:1}),
137039171:(2,{2:1,5:1,2273:1,6029:1}),
201562549:(2,{2:2,3:1,11:1,317:1,4817:1}),
366533551:(6,{2:1,3:2,5:2,67:1,12157:1}),
3438776323:(3,{2:1,3:3,23:1,139:1,19919:1}),
12644220593:(3,{2:4,3271:1,241597:1}),
27649800679:(3,{2:1,3:1,199:1,23157287:1}),
6698996796769:(22,{2:5,3:1,17:2,131:1,541:1,3407:1}),
86867441510293:(2,{2:2,3:2,121889:1,19796573:1}),
702083738841169:(14,{2:4,3:1,23:2,27649800679:1}),
2307982872049973:(2,{2:2,13:1,12907:1,3438776323:1}),
281864588079748181323:(3,{2:1,3:1,17:1,29:1,139:1,54217:1,12644220593:1}),
26944384561449367965569:(6,{2:7,7:1,11:2,2861:1,86867441510293:1}),
30061532271200771680373:(2,{2:2,11:1,251:1,3877:1,702083738841169:1}),
45658337414758411992375293261:(2,{2:2,5:1,193:1,439:1,26944384561449367965569:1}),
6198769702201342325166664078381:(2,{2:2,3:1,5:1,366533551:1,281864588079748181323:1}),
8028075716879903632851071035307329:(13,{2:6,3:3,7:1,22077941:1,30061532271200771680373:1}),
502729369534587484178536424952769571:(2,{2:1,5:1,79:2,521:1,6698996796769:1,2307982872049973:1}),
140296767067462385248181758419325329763:(2,{2:1,3:2,7:2,67:1,383:1,6198769702201342325166664078381:1}),
41375632571435619122861904846462841232443:(14,{2:1,3:1,11:1,29:1,43:1,502729369534587484178536424952769571:1}),
10945182029153565160089350748875658206996051013021439:(3,{2:1,3:2,47:1,59:1,137:1,229:1,853:1,1020667:1,8028075716879903632851071035307329:1}),
11530954013595413823011022769277064657070141773994116447622898153:(3,{2:3,1261177:1,137039171:1,201562549:1,41375632571435619122861904846462841232443:1})}
P = (103, 107, 151, 179)
EXPECTED = {103:(63,13),107:(3,2),151:(7,3),179:(3,2)}
WITNESS = {103:(61,3721,7),107:(71,5041,31),151:(89,7921,59),179:(23,12167,20)}

@lru_cache(None)
def prime(n):
    assert n >= 2
    if n < 10**6:
        assert all(n%d for d in range(2,isqrt(n)+1)), n
        return True
    a, fs = CERTS[n]
    assert all(r<n and e>0 and prime(r) for r,e in fs.items())
    assert prod(r**e for r,e in fs.items()) == n-1
    assert pow(a,n-1,n)==1
    assert all(gcd(pow(a,(n-1)//r,n)-1,n)==1 for r in fs)
    return True

def height(n,p):
    h=0
    while n>=p:
        n//=p; h+=1
    return h

@lru_cache(None)
def prefix(p,K,j):
    M=p**K; a=[0]
    for r in range(1,p):
        a.append((a[-1]+pow(pow(r,-1,M),j+1,M))%M)
    return tuple(a)

@lru_cache(None)
def ps(B,j):
    a,b=divmod(B**(j+1)-sum(comb(j+1,i)*ps(B,i) for i in range(j)),j+1)
    assert b==0
    return a

def units(n,p,K):
    B,r=divmod(n,p)
    return sum((-p)**j*(ps(B,j)*prefix(p,K,j)[-1]+B**j*prefix(p,K,j)[r]) for j in range(K))%p**K

def scaled(n,p,K):
    h=height(n,p)
    return sum(p**(h-j)*units(n//p**j,p,K-h+j) for j in range(h+1) if K-h+j>0)%p**K

def tree(p):
    a=prefix(p,1,0); nodes=[i for i in range(1,p) if a[i]==0]; out=[]; level=0
    while nodes:
        new=[]
        for n in nodes:
            h=height(n,p); v=scaled(n,p,h+2)
            assert v%p**h==0
            z=v//p**h; assert z%p==0
            out.append((n,z))
            new.extend(n*p+r for r,x in enumerate(a) if x==-(z//p)%p)
        nodes=new; level+=1
    return out,level

def main():
    for p in P:
        assert prime(p) and p%4==3
        out,levels=tree(p)
        assert (len(out),levels)==EXPECTED[p]
        assert not any(n%4==3 and n%p and z==p*p-p for n,z in out)
        assert not any(n%4==3 and n%p and z==0 for n,z in out)
        # independent direct harmonic comparisons through 3p
        for n in range(1,3*p+1):
            h=height(n,p); M=p**(h+3); direct=0
            for k in range(1,n+1):
                j=0; u=k
                while u%p==0: u//=p; j+=1
                direct += p**(h-j)*pow(u,-1,M)
            assert scaled(n,p,h+3)==direct%M
        H=sum((Fraction(1,k) for k in range(1,p+1)),Fraction())
        fs=FACTORS[p]
        assert prod(q**e for q,e in fs.items())==H.numerator
        assert all(e==1 and prime(q) for q,e in fs.items())
        checked=[]
        for q in fs:
            if q!=p and q%4==3 and pow(q,(p-1)//2,p)==p-1:
                assert H.denominator%q
                u=(H.numerator+q*H.denominator)%(q*q)
                assert u!=0
                checked.append((q,u))
        l,Q,u=WITNESS[p]; n=p*p
        assert prime(l) and l>3 and n%l
        assert Q==l**height(n,l) and 2*Q<=n<3*Q
        assert n*(pow(2,n,l)+1)*pow(3,-1,l)%l==u
        assert pow(u,(l-1)//2,l)==l-1
        print(p,len(out),levels,'reverse tests',checked,'square',l,Q,u)
    print('all certificates passed',prime.cache_info())

if __name__=='__main__': main()
