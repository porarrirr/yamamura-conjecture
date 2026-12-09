from functools import lru_cache
from math import lcm, log
from sympy import Poly, symbols

p=13
x=symbols('x')

def mul(a,b,f):
    d=len(f)-1
    c=[0]*(2*d-1)
    for i in range(d):
        for j in range(d):
            c[i+j]+=a[i]*b[j]
    for i in range(2*d-2,d-1,-1):
        for j in range(d):
            c[i-d+j]-=c[i]*f[j]
    return tuple(t%p for t in c[:d])

@lru_cache(None)
def table(f):
    d=len(f)-1
    one=(1,)+(0,)*(d-1)
    alpha=((-f[0])%p,) if d==1 else (0,1)+(0,)*(d-2)
    assert alpha not in [(0,)*d,one]
    from itertools import product
    squares={mul(a,a,f) for a in product(range(p),repeat=d)}
    assert len(squares)==(p**d+1)//2
    def sub1(a): return ((a[0]-1)%p,)+a[1:]
    def char(a): return 0 if not any(a) else (1 if a in squares else -1)
    sign=char(sub1(alpha))
    z=one; t=[]
    while True:
        t.append(sign*char(sub1(z)))
        z=mul(z,alpha,f)
        if z==one: break
        assert len(t)<p**d
    assert (p**d-1)%len(t)==0
    return t

def factors(m):
    h=Poly(sum(pow(j,-1,p)*x**j for j in range(1,m+1)),x,modulus=p)
    _,fs=h.factor_list()
    return [(tuple(int(c)%p for c in reversed(f.all_coeffs())),e) for f,e in fs]

def band(m):
    fs=factors(m)
    ts=[(table(f),e) for f,e in fs if f not in [(0,1),(p-1,1)]]
    at1=any(f==(p-1,1) for f,e in fs)
    M=lcm(2,p if at1 else 1,*(len(t) for t,e in ts))
    def char(s):
        if at1 and s%p==0:return 0
        a=1
        for t,e in ts:
            c=t[s*s%len(t)]
            if not c:return 0
            a*=c**e
        return a
    counts=tuple(sum(char(s)==c for s in range(1,M,2)) for c in (-1,0,1))
    assert sum(counts)==M//2
    return M,counts,char

def direct(n,m):
    # Full degree G_n versus actual normalized polynomial mod 13.
    q=1
    while q*p<=n:q*=p
    assert q>=p and n//q==m
    G=Poly(sum(x**j for j in range(n)),x,modulus=p)
    A=Poly(sum(pow(j,-1,p)*x**(j*q) for j in range(1,m+1)),x,modulus=p)
    r=int(G.resultant(A))%p
    return 0 if r==0 else (1 if pow(r,(p-1)//2,p)==1 else -1)

if __name__=='__main__':
    selected=(1,2,3,4,5,6,7,8,10,12)
    result={m:band(m) for m in selected}
    beta=0
    for m,(M,counts,_) in result.items():
        beta+=counts[0]/(M//2)*log((m+1)/m)/log(p)
        print(m,M,counts,flush=True)
    a=log(7/6)/log(2)
    print('beta',beta,'dyadic unresolved',a,'joint remaining upper',a*(1-beta), 'combined lower',1-a*(1-beta),flush=True)
    checked=0
    for s in range(5,32,2):
        n=s*s;q=1
        while q*p<=n:q*=p
        m=n//q
        if m in result:
            assert direct(n,m)==result[m][2](s),(s,m)
            checked+=1
    print('direct checks',checked)
