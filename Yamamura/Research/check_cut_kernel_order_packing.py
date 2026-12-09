from math import gcd,lcm,isqrt,prod
from functools import lru_cache
from sympy import factorint, totient, n_order, isprime, primitive_root

def oddpart(x): return x//(x&-x)
def H(n): return lcm(*(oddpart(int(q)-1) for q in factorint(n)))
def cost(u,h): return (u//gcd(u,h)+1)*u

def packing(f,h,n):
    if f%2==0: return None
    a=[int(q)**int(v) for q,v in factorint(f).items()]
    @lru_cache(None)
    def dp(mask):
        if not mask:return 0
        sub=mask; best=len(a)+1
        while sub:
            if sub & (mask&-mask) and cost(prod(a[i] for i in range(len(a)) if sub>>i&1),h)<=n:
                k=dp(mask^sub)
                if k is not None:best=min(best,k+1)
            sub=(sub-1)&mask
        return None if best>len(a) else best
    return dp((1<<len(a))-1)

def orders(c):
    t=int(totient(c)); fs=list(map(int,factorint(t)))
    out={}
    for a in range(1,c):
        if gcd(a,c)!=1:continue
        f=t
        for q in fs:
            while f%q==0 and pow(a,f//q,c)==1:f//=q
        out[a]=f
    return out

def exhaustive(n,c):
    h=H(n); o=orders(c)
    allowed=[a for a,f in o.items() if f%2 and cost(f,h)<=n]
    # Independent BFS in actual modular unit group, not in order-component space.
    dist={1:0}; front=[1]
    while front:
        nf=[]
        for a in front:
            for b in allowed:
                ab=a*b%c
                if ab not in dist:dist[ab]=dist[a]+1;nf.append(ab)
        front=nf
    by_order={f:packing(f,h,n) for f in set(o.values())}
    assert all(dist.get(a)==by_order[f] for a,f in o.items())
    print(n,c,len(o),len(allowed),len(dist),max(dist.values()))
    return len(o)

if __name__=='__main__':
    total=sum(exhaustive(n,c) for n,c in [(225,225),(441,441),(2025,2025),(13689,13689),(53361,53361)])
    n,c,p=53361,53361,53377; h=H(n); f=int(n_order(p,c))
    assert isprime(p) and 3*2**15<=2*n and 4*n<7*2**15
    assert (h,f,f//gcd(f,h),cost(f,h),packing(f,h,n))==(15,1155,77,90090,2)
    assert cost(21,h)<=n and cost(55,h)<=n
    assert all(cost(int(n_order(p,int(q)**int(a))),h)<=n for q,a in factorint(c).items())
    assert f//gcd(f,h)<isqrt(n) and p<(n+1)**2
    print('strict order-packing control',n,p,h,f,packing(f,h,n))
    # Full independent actual root census above degree; this is known, not a new witness.
    n,p=441,883; mod=p*p; assert isprime(p)
    coeff=[1]+[pow(k,-1,mod) for k in range(1,n+1)]
    g=int(primitive_root(p)); roots=[pow(g,(p-1)//n*i,p) for i in range(1,n)]
    found=[]
    for z in roots:
        w=z%mod
        w=(w-(pow(w,n,mod)-1)*pow(n*pow(w,n-1,mod),-1,mod))%mod
        assert pow(w,n,mod)==1
        v=0
        for a in reversed(coeff):v=(v*w+a)%mod
        if v%p==0:found.append((z,int(n_order(z,p)),v))
    assert found==[(780,441,736422)]
    print('actual full root census',n,p,found)
    print('PASS',total,'unit residues')
    # Exact integral resultants, independent of the coset inequality.
    from math import lcm
    from sympy import Symbol, resultant, cyclotomic_poly
    x=Symbol('x'); n=49; p=88725463
    assert isprime(p)
    L=lcm(*range(1,n+1))
    A=L+sum((L//k)*x**k for k in range(1,n+1))
    R=[int(resultant(cyclotomic_poly(d,x),A,x)) for d in (7,49)]
    assert [r.bit_length() for r in R]==[427,2998]
    assert [r%(p*p) for r in R]==[4966118901317472,6837076658890838]
    assert R[0]%p==0 and R[0]%(p*p)!=0 and R[1]%p!=0
    assert int(n_order(p,n))==7 and packing(7,H(n),n) is None
    print('actual n=49 forbidden order control PASS')
