from collections import defaultdict
from fractions import Fraction
from time import monotonic
from math import gcd, isqrt, prod

def vp(n,p):
    v=0
    while n%p==0: n//=p;v+=1
    return v

class Blocks:
    def __init__(self,p,K):
        self.p,self.K=p,K
        self.mod=[p**k for k in range(K+1)]
        e=sum(vp(j,p) for j in range(1,K+1)); M=p**(K+e)
        f=[sum(pow(p*b+s,-1,M) for s in range(1,p))%M for b in range(K)]
        self.c=[]; u=1;v=0
        for j in range(1,K+1):
            a=vp(j,p);v+=a;u=u*(j//p**a)%M
            assert f[0]%p**v==0
            c=(f[0]//p**v)*pow(u,-1,self.mod[K])%self.mod[K]
            assert c%p**max(0,j-1-a)==0
            self.c.append(c)
            f=[(y-x)%M for x,y in zip(f,f[1:])]
    def coeff(self,k):
        m=self.mod[k];c=[x%m for x in self.c[:k]]
        while c and not c[-1]:c.pop()
        return c
    def full(self,B,k,c=None):
        m=self.mod[k];c=self.coeff(k) if c is None else c
        B%=m;z=0
        for j in range(len(c),0,-1):z=(z*(B-j)+c[j-1])%m
        return B*z%m
    def tree(self):
        p,K=self.p,self.K; M=self.mod[K];by=defaultdict(list);v=0;gen=[]
        for r in range(p):
            if r:v=(v+pow(r,-1,M))%M
            by[v%p].append(r)
            if r and v%p==0:gen.append((r,v))
        nodes=[];level=1
        while gen:
            k=K-level+1
            if k<2:return False,level,nodes
            new=[];m=self.mod[k-1];c=self.coeff(k-1)
            for a,v in gen:
                assert v%p==0
                nodes.append((a,v%(p*p)))
                rs=by[(-v//p)%p]
                if not rs:continue
                b=p*a;w=(v//p+self.full(a,k-1,c))%m
                if 0 in rs:new.append((b,w))
                if rs[-1]==0:continue
                b0=b%m
                pre=[1]
                for r in range(1,rs[-1]+1):pre.append(pre[-1]*(b0+r)%m)
                inv=pow(pre[-1],-1,m);invs=[0]*len(pre)
                for r in range(len(pre)-1,0,-1):
                    invs[r]=inv*pre[r-1]%m;inv=inv*(b0+r)%m
                for r in range(1,len(pre)):
                    w=(w+invs[r])%m
                    if r in rs:new.append((b+r,w))
            gen=new;level+=1
            if level%25==0:print('progress',level,len(nodes),len(gen),flush=True)
        return True,level,nodes

CERT={3313251055559:(7,{2:1,423287:1,3913717:1}),3913717:(2,{2:2,3:1,326143:1}),27738488095416011:(2,{2:1,5:1,11:1,727:1,130553:1,2656861:1}),2656861:(2,{2:2,3:1,5:1,44281:1})}
def prime(n):
    assert n>=2
    if n<10**6:
        assert all(n%d for d in range(2,isqrt(n)+1))
    else:
        a,fs=CERT[n]
        assert prod(q**e for q,e in fs.items())==n-1
        for q in fs:prime(q)
        assert pow(a,n-1,n)==1
        assert all(gcd(pow(a,(n-1)//q,n)-1,n)==1 for q in fs)
    return True

if __name__=='__main__':
    p=83;K=340;t=monotonic();B=Blocks(p,K)
    for n in (0,1,2,7,19,37,100):
        for k in range(1,8):
            m=p**k;assert B.full(n,k)==sum(pow(i,-1,m) for i in range(1,p*n+1) if i%p)%m
    ok,l,nodes=B.tree();bad=[n for n,v in nodes if n%4==3 and v==p*p-p];deep=[n for n,v in nodes if n%4==3 and n%p and v==0]
    assert (ok,l,len(nodes),len(bad),len(deep))==(True,339,43038,143,149)
    assert len(set(n for n,v in nodes))==len(nodes)
    small=euler=0
    for n in bad:
        if any(n%d==0 and n!=d for d in range(3,1000,2)):small+=1;continue
        assert pow(p,(n-1)//2,n)!=n-1;euler+=1
    print('complete tree',l,len(nodes),'small-divisor exclusions',small,'Euler exclusions',euler)
    H=sum((Fraction(1,i) for i in range(1,p+1)),Fraction());N,D=H.numerator,H.denominator
    fs=[109,366599,3313251055559,27738488095416011]
    assert prod(fs)==N and all(prime(q) for q in fs)
    eligible=[q for q in fs if q%4==3 and pow(q,41,p)==82]
    assert eligible==[366599] and (N+366599*D)%366599**2==125313436373
    q=2339;n=p*p;assert prime(p) and prime(q) and 2*q<=n<3*q and n<q*q
    u=n*(pow(2,n,q)+1)*pow(3,-1,q)%q
    assert u==77 and pow(u,(q-1)//2,q)==q-1
    print('reverse and square PASS; seconds',monotonic()-t)
