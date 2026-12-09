"""Exact unramified nonlinear singular orbit audit (Python 3 + SymPy)."""
from math import isqrt, gcd as igcd, prod
from functools import lru_cache
from sympy import Poly, Symbol, factorint, gcd, isprime
from sympy.utilities.exceptions import SymPyDeprecationWarning
import warnings
warnings.filterwarnings('ignore', category=SymPyDeprecationWarning)
x=Symbol('x')

class Ring:
    def __init__(self,p,k,g):
        self.p=p; self.M=p**k; self.g=tuple(g); self.d=len(g)-1
        self.one=(1,)+(0,)*(self.d-1)
        self.x=tuple([(-g[0])%self.M] if self.d==1 else [0,1]+[0]*(self.d-2))
    def mul(self,a,b):
        M=self.M; d=self.d; c=[0]*(2*d-1)
        for i,u in enumerate(a):
            for j,v in enumerate(b): c[i+j]+=u*v
        for i in range(2*d-2,d-1,-1):
            t=c[i]%M
            for j in range(d):c[i-d+j]-=t*self.g[j]
        return tuple(v%M for v in c[:d])
    def pow(self,a,n):
        b=self.one
        while n:
            if n&1:b=self.mul(b,a)
            a=self.mul(a,a);n//=2
        return b
    def addterm(self,a,b,c):return tuple((u+c*v)%self.M for u,v in zip(a,b))
    def teich(self,k):
        z=self.pow(self.x,self.p**(self.d*(k-1)))
        assert self.pow(z,self.p**self.d)==z
        assert tuple(t%self.p for t in z)==tuple(t%self.p for t in self.x)
        return z

@lru_cache(None)
def certify_prime(q):
    if q==2:return True
    assert q>2 and q%2==1
    fs=factorint(q-1);assert all(certify_prime(int(r)) for r in fs)
    assert prod(int(r)**a for r,a in fs.items())==q-1
    for a in range(2,q):
        if pow(a,q-1,q)==1 and all(igcd(pow(a,(q-1)//int(r),q)-1,q)==1 for r in fs):return True
    raise AssertionError(q)

def collision_audit(p,g):
    R=Ring(p,1,g);a=(0,)*R.d;w=R.one;v=[a]
    for j in range(1,p):
        w=R.mul(w,R.x);a=R.addterm(a,w,pow(j,-1,p));v.append(a)
    for t in range(1,p):
        assert sum(v[b]==v[b+t] for b in range(p-t))<=max(0,t-R.d)
    return p-1

def coeffs(g):return tuple(int(g.nth(i)) for i in range(g.degree()+1))

def odd_orbits(p,m):
    H=Poly(sum(pow(j,-1,p)*x**j for j in range(1,m+1)),x,modulus=p)
    c,fs=H.factor_list();product=Poly(c,x,modulus=p);out=[]
    for f,a in fs:
        product*=f**a;d=f.degree();g=coeffs(f);R=Ring(p,1,g)
        assert R.pow(R.x,p**d)==R.x
        for q in factorint(d):
            v=R.pow(R.x,p**(d//q));poly=Poly(sum(t*x**i for i,t in enumerate(v))-x,x,modulus=p)
            assert gcd(f,poly).degree()==0
        if d%2==0 or f==Poly(x,x,modulus=p) or f==Poly(x-1,x,modulus=p):continue
        N=p**d-1
        while N%2==0:N//=2
        if R.pow(R.x,N)!=R.one:continue
        for q in factorint(N):
            while N%q==0 and R.pow(R.x,N//q)==R.one:N//=q
        fs=factorint(N);assert all(certify_prime(int(q)) for q in fs)
        assert prod(int(q)**a for q,a in fs.items())==N
        assert R.pow(R.x,N)==R.one and all(R.pow(R.x,N//q)!=R.one for q in fs)
        out.append((g,N))
    assert product==H
    return out

def vals(p,g,k,ends):
    """T_k(D) in unramified quotient; periodic layer sum not needed at depth 2."""
    R=Ring(p,k,g);z=R.teich(k);a=(0,)*R.d;w=R.one;out={};ends=set(ends)
    for j in range(1,max(ends)+1):
        w=R.mul(w,z);v=0;u=j
        while u%p==0:u//=p;v+=1
        assert v<k
        a=R.addterm(a,w,p**(k-1-v)*pow(u,-1,R.M))
        if j in ends:out[j]=a
    return out

def direct(p,g,n,e,k):
    R=Ring(p,k,g);z=R.teich(k);a=R.addterm((0,)*R.d,R.one,p**e);w=R.one
    for j in range(1,n+1):
        w=R.mul(w,z);v=0;u=j
        while u%p==0:u//=p;v+=1
        if e-v<k:a=R.addterm(a,w,p**(e-v)*pow(u,-1,R.M))
    return a

def main():
    cases={43:[6,16,22],11:[6,7],23:[7,9,12,14,17],29:[4,6,9,22],31:[10,11,13,19,22,27]}
    records={};cells=directs=collisions=0
    for p,ms in cases.items():
        for m in ms:
            assert isprime(p) and 1<m<p
            row=[]
            for g,N in odd_orbits(p,m):
                collisions+=collision_audit(p,g)
                V=vals(p,g,2,range(m*p,(m+1)*p));zeros=[D%p for D,t in V.items() if not any(t)]
                assert all(all(v%p==0 for v in t) for t in V.values())
                cells+=p;row.append((len(g)-1,N,zeros,g))
                for b in [0,p-1]+zeros[:1]:
                    D=m*p+b;n=D*p+1;A=direct(p,g,n,2,2)
                    R=Ring(p,1,g);t=tuple(v//p for v in V[D]);expected=R.pow(t,p)
                    assert all(v%p==0 for v in A) and tuple(v//p for v in A)==expected
                    directs+=1
            records[p,m]=row;print(p,m,row,flush=True)
    assert all(not zeros for row in records.values() for d,N,zeros,g in row if d>1)
    assert [t[:3] for t in records[43,6]]==[(1,21,[]),(3,13251,[])]
    assert [t[:3] for t in records[43,16]]==[(1,21,[]),(3,39753,[])]
    assert [t[:3] for t in records[43,22]]==[(1,7,[3]),(3,5679,[])]
    examples=[]
    for p,m,order in [(11,6,80525),(23,9,3218171),(43,22,5679),(31,10,993),(29,4,6097)]:
        root=prod(int(q)**((a+1)//2) for q,a in factorint(order).items())
        for e in range(2,40):
            lo=m*p**e;hi=(m+1)*p**e
            Q=1<<(lo.bit_length()-1)
            found=False
            for Q in [Q,Q*2]:
                a=max(lo,(3*Q+1)//2);b=min(hi,(7*Q+3)//4)
                if a>=b:continue
                u=(isqrt(a-1)+root)//root
                for k in range(u,u+10):
                    s=k*root;n=s*s
                    if not (a<=n<b and s%2 and s%p):continue
                    active=[(d,N,g) for d,N,z,g in records[p,m] if n%N==0]
                    if len(active)!=1 or active[0][0]==1:continue
                    d,N,g=active[0];D=n//p**(e-1);assert any(vals(p,g,2,[D])[D]);assert 6*Q<=4*n<7*Q
                    examples.append((p,m,e,s,n,d));found=True;break
                if found:break
            if found:break
        assert found
    print('hard-quarter examples',examples)
    print('PASS',len(records),'bands',cells,'second digit tests',directs,'direct sums',collisions,'collision bounds',certify_prime.cache_info().currsize,'Lucas certificates')
    return records

if __name__=='__main__':main()
