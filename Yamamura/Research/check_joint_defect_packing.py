from math import gcd,lcm,prod
from itertools import product
from functools import lru_cache
import sympy as sp

def defect(c,H,x):
    return c//gcd(c,pow(x,H,c)-1)

def packing(weights,cap,k):
    weights=tuple(weights)
    @lru_cache(None)
    def go(mask,k):
        if not mask:return 0
        if not k:return float('inf')
        a=mask&-mask;sub=mask;out=float('inf')
        while sub:
            if sub&a:
                b=prod(w for i,w in enumerate(weights) if sub>>i&1)
                if b<=cap:out=min(out,b-1+go(mask^sub,k-1))
            sub=(sub-1)&mask
        return out
    return go((1<<len(weights))-1,k)

# Independent exhaustive ordered-bin assignment.
checks=0
for w in [(3,5),(3,7,11),(9,25,7),(3,5,7,11),(9,25,49,11)]:
    for cap in range(2,100):
        for k in range(1,5):
            opts=[]
            for a in product(range(k),repeat=len(w)):
                b=[prod(w[i] for i in range(len(w)) if a[i]==j) for j in range(k)]
                if max(b)<=cap:opts.append(sum(v-1 for v in b))
            assert packing(w,cap,k)==min(opts,default=float('inf'))
            checks+=1
print('packing vs exhaustive:',checks)
# Actual hard degree, arithmetic demand (NOT asserted to be its norm kernel).
qs=(7,11,13);s=prod(q**3 for q in qs);n=s*s;k=n.bit_length()-1
H=lcm(*((q-1)//((q-1)&-(q-1)) for q in qs));x=1+prod(qs)
w=[q**5 for q in qs]
assert 6*2**k<=4*n<7*2**k and H==15
assert defect(n,H,x)==prod(w) and max(w)<s and min(w[i]*w[j] for i in range(3) for j in range(i+1,3))>=s
assert packing(w,s-1,2)==float('inf') and packing(w,s-1,3)==sum(w)-3
print('hard arithmetic control:',s,n,k,H,defect(n,H,x),w,packing(w,s-1,3))
# Independent actual lower-conductor gcd and root lift checks.
X=sp.Symbol('X')
for n,p in [(441,883),(14161,44269)]:
    assert sp.isprime(p) and p>n
    H=lcm(*((q-1)//((q-1)&-(q-1)) for q in sp.factorint(n)))
    co=[1]+[pow(i,-1,p*p) for i in range(1,n+1)]
    found=[]
    for d in sp.divisors(n):
        if d==1 or (n==14161 and d==n):continue
        row=[0]*d
        for i,v in enumerate(co):row[i%d]=(row[i%d]+v)%(p*p)
        f=sp.Poly.from_list(row[::-1],X,modulus=p)
        cycl=sp.Poly(sp.cyclotomic_poly(d,X),X,modulus=p)
        g=sp.gcd(f,cycl)
        if g.degree()==0:continue
        assert g.degree()==1,(n,p,d,g.degree())
        root=(-int(g.nth(0))*pow(int(g.nth(1)),-1,p))%p
        lift=(root-((pow(root,d,p*p)-1)//p)*pow(d*pow(root,d-1,p),-1,p)*p)%(p*p)
        assert pow(lift,d,p*p)==1
        val=0
        for v in reversed(co):val=(val*lift+v)%(p*p)
        assert val%p==0 and val!=0
        found.append((d,root,lift,val))
    print('actual row:',n,p,'defect',defect(n,H,p),'singular',found)
    assert len(found)==1
    if n==14161:assert found[0][0]==119 and defect(n,H,p)==119
    else:assert found[0][0]==441
print('PASS')
