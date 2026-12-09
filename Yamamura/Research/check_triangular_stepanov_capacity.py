from math import gcd, isqrt
from collections import defaultdict
from sympy import Poly, symbols, isprime, n_order

x = symbols('x')
def cube(n):
    lo, hi = 0, 1
    while hi**3 <= n: hi *= 2
    while hi-lo > 1:
        m = (lo+hi)//2
        if m**3 <= n: lo=m
        else: hi=m
    return lo

def parameters(n):
    h=cube(4*n); A=h*h//4; C=h; T=3*h//2-1; D=2*A
    return A,C,T,D

def bound(n):
    A,C,T,D=parameters(n)
    return (A-1+n*T)//D

def old_bound(n):
    h=cube(2*n); A=h*h//2
    return (A-1+n*(3*h-2))//(2*A)

def derivative(v,n,p):
    out=defaultdict(int)
    for (a,b,c),w in v.items():
        for key, value in [((a,b,c),(a+n*b)*w),((a+1,b,c),-(a+n*b)*w)]:out[key]=(out[key]+value)%p
        if c:
            out[a+1,b,c-1]=(out[a+1,b,c-1]+c*w)%p
            out[a+1,b+1,c-1]=(out[a+1,b+1,c-1]-c*w)%p
    return {key:v for key,v in out.items() if v}

def null_vector(rows,p):
    rows=[list(r) for r in rows if any(r)]; N=len(rows[0]); piv=[]; i=0
    for j in range(N):
        z=next((z for z in range(i,len(rows)) if rows[z][j]),None)
        if z is None:continue
        rows[i],rows[z]=rows[z],rows[i];w=pow(rows[i][j],-1,p);rows[i]=[(v*w)%p for v in rows[i]]
        for z in range(i+1,len(rows)):
            w=rows[z][j]
            if w:rows[z]=[(a-w*b)%p for a,b in zip(rows[z],rows[i])]
        piv.append(j);i+=1
        if i==len(rows):break
    free=next(j for j in range(N) if j not in piv); v=[0]*N;v[free]=1
    for r,j in reversed(list(zip(rows,piv))):v[j]=-sum(r[k]*v[k] for k in range(j+1,N))%p
    return v

def aux_check(n,p):
    A,C,T,D=parameters(n);basis=[(a,b,c) for a in range(A) for c in range(C) for b in range(T-c+1)]
    rows=[[0]*len(basis) for _ in range(D*A+D*(D-1)//2)]
    for i,key in enumerate(basis):
        v={key:1};offset=0
        for j in range(D):
            for (a,b,c),w in v.items():
                if c==0:rows[offset+a][i]=(rows[offset+a][i]+w)%p
            offset+=A+j;v=derivative(v,n,p)
    coeff=null_vector(rows,p)
    assert any(coeff) and all(sum(a*b for a,b in zip(row,coeff))%p==0 for row in rows)
    f=Poly(1+sum(pow(j,-1,p)*x**j for j in range(1,n+1)),x,modulus=p)
    powers=[f**c for c in range(C)]; psi=Poly(0,x,modulus=p)
    for (a,b,c),w in zip(basis,coeff):
        if w:psi+=Poly(w*x**(a+n*b),x,modulus=p)*powers[c]
    g=f.gcd(Poly(sum(x**j for j in range(n)),x,modulus=p))
    assert not psi.is_zero and psi.degree()<=A-1+n*T and (psi%(g**D)).is_zero
    return g.degree()

for n in range(4,10001):
    A,C,T,D=parameters(n); N=sum(T-c+1 for c in range(C))
    assert A*C<=n and D<=n and A*N>D*A+D*(D-1)//2
for n,p in [(9,11),(13,17),(19,23),(25,31),(27,29),(35,43)]:
    print('aux',n,p,aux_check(n,p))
count=0; positive=0
for n in range(5,150,2):
    for p in [p for p in range(n+1,n+30) if isprime(p)][:3]:
        f=Poly(1+sum(pow(j,-1,p)*x**j for j in range(1,n+1)),x,modulus=p)
        g=f.gcd(Poly(sum(x**j for j in range(n)),x,modulus=p))
        assert g.degree()<=bound(n)
        count+=1; positive+=g.degree()>0
# Mixed collision exclusion; only necessary support conditions, not actual norm divisibility.
n=1819801;p=23954881;d=95779;e=25631
assert isqrt(n)**2==n and isqrt(n)%2==1 and 3*2**20<=2*n and 4*n<7*2**20
assert isprime(p) and p>n and n%d==n%e==0
f=int(n_order(p,d));g=int(n_order(p,e));B=int(n_order(p,19*71));J=f//B;H=g//B
assert (f,g,B,J,H)==(22365,5985,315,71,19)
assert f%2==g%2==1 and max(f,g)<=bound(n)<f+g<=old_bound(n)
assert (J+1)*f<=n and (H+1)*g<=n and (gcd(J,H)+1)*(f+g)<=n
print('PASS',count,'direct gcd controls;',positive,'nonzero; cut:',n,p,d,e,f,g,bound(n),old_bound(n))
