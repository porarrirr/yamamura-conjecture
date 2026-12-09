"""Exact harmonic-tree and Lucas certificates; Python >=3.9, stdlib only."""
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt, prod

FACTORS = {
    103: [659, 1637, 140296767067462385248181758419325329763],
    107: [114713, 3110651, 5006069, 45658337414758411992375293261],
    127: [36224297430743310519741406921577722033292201622850612663],
    131: [137, 6192569, 715023989, 2656978529, 5921979796442266082688688061467],
}
# n: (base, full factorization of n-1)
CERT = {
366533551:(6,{2:1,3:2,5:2,67:1,12157:1}),
12644220593:(3,{2:4,3271:1,241597:1}),
281864588079748181323:(3,{2:1,3:1,17:1,29:1,139:1,54217:1,12644220593:1}),
6198769702201342325166664078381:(2,{2:2,3:1,5:1,366533551:1,281864588079748181323:1}),
140296767067462385248181758419325329763:(2,{2:1,3:2,7:2,67:1,383:1,6198769702201342325166664078381:1}),
3110651:(2,{2:1,5:2,62213:1}),
5006069:(2,{2:2,71:1,17627:1}),
4949143:(6,{2:1,3:1,11:2,17:1,401:1}),
19796573:(2,{2:2,4949143:1}),
86867441510293:(2,{2:2,3:2,121889:1,19796573:1}),
26944384561449367965569:(6,{2:7,7:1,11:2,2861:1,86867441510293:1}),
45658337414758411992375293261:(2,{2:2,5:1,193:1,439:1,26944384561449367965569:1}),
6192569:(3,{2:3,774071:1}),
25536571:(2,{2:1,3:1,5:1,19:1,71:1,631:1}),
715023989:(2,{2:2,7:1,25536571:1}),
83030579:(2,{2:1,487:1,85247:1}),
2656978529:(3,{2:5,83030579:1}),
16063153:(5,{2:4,3:1,7:1,47807:1}),
192757837:(2,{2:2,3:1,16063153:1}),
1156547023:(3,{2:1,3:1,192757837:1}),
10844410897013:(2,{2:2,7:1,11:1,149:1,503:1,469787:1}),
1153870544799881316291509:(2,{2:2,23:1,1156547023:1,10844410897013:1}),
5921979796442266082688688061467:(2,{2:1,3:1,7:1,89:1,1373:1,1153870544799881316291509:1}),
28731077:(2,{2:2,11:1,349:1,1871:1}),
337810969:(13,{2:3,3:2,11:1,31:1,13759:1}),
64299511:(3,{2:1,3:2,5:1,11:1,107:1,607:1}),
3471659197913:(3,{2:3,17:1,397:1,64299511:1}),
19975927024791403:(2,{2:1,3:1,7:1,137:1,3471659197913:1}),
3427509510767758509547:(2,{2:1,3:1,28597:1,19975927024791403:1}),
14678446580243356527475409381:(2,{2:2,5:1,233:1,919:1,3427509510767758509547:1}),
102426200236938141848723406660619:(2,{2:1,3:1,1163:1,14678446580243356527475409381:1}),
112873672661105832317293194140002139:(2,{2:1,19:1,29:1,102426200236938141848723406660619:1}),
36224297430743310519741406921577722033292201622850612663:(3,{2:1,3:2,11:1,167:1,28731077:1,337810969:1,112873672661105832317293194140002139:1}),
}

@lru_cache(None)
def prime(n):
    assert n >= 2
    if n < 10**6:
        assert all(n%d for d in range(2,isqrt(n)+1))
    else:
        a,fs=CERT[n]
        assert prod(q**e for q,e in fs.items()) == n-1
        for q in fs:
            assert q<n and prime(q)
        assert pow(a,n-1,n)==1
        assert all(gcd(pow(a,(n-1)//q,n)-1,n)==1 for q in fs)
    return True

class Blocks:
    def __init__(self,p,K):
        self.p,self.K=p,K
        self.mod=[p**k for k in range(K+1)]
        M=self.mod[K]
        f=[sum(pow(p*b+s,-1,M) for s in range(1,p))%M for b in range(K)]
        self.d=[]
        while f:
            self.d.append(f[0]);f=[(y-x)%M for x,y in zip(f,f[1:])]
    def full(self,B,k):
        # U(pB) mod p^k, using exact integer binomial coefficients.
        m=self.mod[k];c=1;v=0
        for j in range(1,min(k,B)+1):
            c=c*(B-j+1)//j
            v=(v+(c%m)*(self.d[j-1]%m))%m
        return v
    def tree(self):
        p,K=self.p,self.K;M=self.mod[K]
        by=defaultdict(list);v=0;gen=[]
        for r in range(p):
            if r:v=(v+pow(r,-1,M))%M
            by[v%p].append(r)
            if r and v%p==0:gen.append((r,v))
        nodes=[];level=1
        while gen:
            k=K-level+1
            if k<2:return False,level,nodes
            new=[];m=self.mod[k-1]
            for a,v in gen:
                assert v%p==0
                nodes.append((a,v%(p*p)))
                rs=by[(-v//p)%p]
                if not rs:continue
                b=p*a;w=(v//p+self.full(a,k-1))%m
                if 0 in rs:new.append((b,w))
                # Batch inversion of all nonzero residue denominators.
                pre=[1]
                for r in range(1,p):pre.append(pre[-1]*(b+r)%m)
                inv=pow(pre[-1],-1,m);invs=[0]*p
                for r in range(p-1,0,-1):
                    invs[r]=inv*pre[r-1]%m;inv=inv*(b+r)%m
                for r in range(1,p):
                    w=(w+invs[r])%m
                    if r in rs:new.append((b+r,w))
            gen=new;level+=1
        return True,level,nodes


def main():
    checks=0
    for p,K in [(83,17),(103,20),(107,5),(127,147),(131,5),(139,5)]:
        assert prime(p)
        block=Blocks(p,K)
        for B in (0,1,2,7,19,37):
            for k in range(1, min(K,7)+1):
                m=p**k
                assert block.full(B,k)==sum(pow(i,-1,m) for i in range(1,p*B+1) if i%p)%m
                checks+=1
        ok,level,nodes=block.tree()
        bad=[n for n,v in nodes if n%4==3 and v==p*p-p]
        deep=[n for n,v in nodes if n%4==3 and n%p and v==0]
        eligible=[n for n in bad if pow(p,(n-1)//2,n)==n-1]
        assert len(set(n for n,v in nodes))==len(nodes)
        expected={83:(False,17,99,0,0,0),103:(True,14,63,0,0,0),107:(True,3,3,0,0,0),127:(True,146,3515,10,0,9),131:(True,4,7,0,0,0),139:(True,3,3,0,0,0)}[p]
        assert (ok,level,len(nodes),len(bad),len(eligible),len(deep))==expected
        # independent direct rational checks for small tree nodes
        for n,v in nodes:
            if n>3000:continue
            H=sum((Fraction(1,i) for i in range(1,n+1)),Fraction())
            assert H.denominator%p and H.numerator*pow(H.denominator,-1,p*p)%(p*p)==v
            checks+=1
        print(p,expected,'Euler exclusions',len(bad)-len(eligible))
    for p,fs in FACTORS.items():
        H=sum((Fraction(1,i) for i in range(1,p+1)),Fraction())
        N,D=H.numerator,H.denominator
        assert prod(fs)==N and all(prime(q) for q in fs)
        for q in fs:
            if q%4==3 and pow(q,(p-1)//2,p)==p-1:
                u=(N+q*D)%q**2
                assert u!=0
                print('reverse',p,q,u)
    for p,l,Q,u in [(103,61,3721,7),(107,71,5041,31),(127,83,6889,66),(131,5737,5737,5132)]:
        assert prime(l) and l!=p and 2*Q<=p*p<3*Q and p*p<l*Q
        z=Q
        while z%l==0:z//=l
        assert z==1 and p*p*(pow(2,p*p,l)+1)*pow(3,-1,l)%l==u
        assert pow(u,(l-1)//2,l)==l-1
    print('direct controls',checks,'certified primes',prime.cache_info().currsize)

if __name__=='__main__':main()
