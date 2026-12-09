from functools import lru_cache
from collections import Counter
import sympy as sp
from sympy import Poly
from sympy.polys.polytools import factor_list
X=sp.Symbol('x')

def trim(a):
    a=list(a)
    while len(a)>1 and not a[-1]: a.pop()
    return tuple(a)

def mul(a,b,p,f):
    d=len(f)-1; c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]=(c[i+j]+x*y)%p
    for i in range(len(c)-1,d-1,-1):
        z=c[i]
        for j in range(d): c[i-d+j]=(c[i-d+j]-z*f[j])%p
    return trim(c[:d])
def add(a,b,p):
    return trim(((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0))%p for i in range(max(len(a),len(b))))
def power(a,n,p,f):
    b=(1,)
    while n:
        if n&1:b=mul(b,a,p,f)
        n//=2
        if n:a=mul(a,a,p,f)
    return b
def neg(a,p):return tuple(-x%p for x in a)
def chi(a,p):return 0 if a%p==0 else (1 if pow(a%p,(p-1)//2,p)==1 else -1)
def root(f,p): return (-f[0]%p,) if len(f)==2 else (0,1)
def reciprocal(f,p):return tuple(x*pow(f[0],-1,p)%p for x in reversed(f))
def canonical(f,p):
    g=reciprocal(f,p)
    return (f,0) if f<=g else (g,1)
def eta(f,p):return chi((-1)**(len(f)-1)*sum(f),p)

def minpoly(a,p,f):
    seq=[a]; b=power(a,p,p,f)
    while b!=a:
        assert len(seq)<len(f)-1
        seq.append(b); b=power(b,p,p,f)
    coeff=[(1,)]
    for b in seq:
        out=[(0,)]*(len(coeff)+1)
        for j,c in enumerate(coeff):
            out[j]=add(out[j],neg(mul(c,b,p,f),p),p)
            out[j+1]=add(out[j+1],c,p)
        coeff=out
    assert all(len(c)==1 for c in coeff)
    return tuple(c[0] for c in coeff)
@lru_cache(None)
def factors(p,m):
    h=Poly(sum((m*pow(j,-1,p)%p)*X**(j-1) for j in range(1,m+1)),X,modulus=p)
    _,fs=factor_list(h)
    return [(tuple(int(c)%p for c in reversed(f.monic().all_coeffs())),mult) for f,mult in fs]

def boundary(n,p,m):
    B=Counter(); sign=1; direct=1; moves=[]
    for f,h in factors(p,m):
        d=len(f)-1;a=root(f,p)
        if a==(1,):
            if n%p==0:return 0,None,None,[]
            direct*=chi(n,p)**h
            sign*=chi(n,p)**h
            continue
        b=power(a,n,p,f)
        if b==(1,):return 0,None,None,[]
        g=minpoly(b,p,f); t=d//(len(g)-1)
        assert d%(len(g)-1)==0
        C,i=canonical(f,p); D,j=canonical(g,p)
        B[C]+=h;B[D]+=h*t
        sign*=chi(C[0],p)**(h*i)*chi(D[0],p)**(h*t*j)
        direct*=eta(f,p)**h*eta(g,p)**(h*t)
        moves.append((f,g,h,t))
    odd=sorted(f for f,k in B.items() if k%2)
    ans=sign
    for f in odd: ans*=eta(f,p)
    assert ans==direct
    return ans,odd,sign,moves

def geom_remainder(n,p,f):
    a=root(f,p); z=(1,); b=(0,); u=a; v=(1,)
    while n:
        if n&1:b=add(b,mul(z,v,p,f),p);z=mul(z,u,p,f)
        n//=2
        if n:v=add(v,mul(u,v,p,f),p);u=mul(u,u,p,f)
    return b

def independent(n,p,m):
    # Norm character by Euler's criterion in each field.
    sign=1
    for f,h in factors(p,m):
        g=geom_remainder(n,p,f)
        r=power(g,(p**(len(f)-1)-1)//2,p,f)
        assert r in [(0,),(1,),(p-1,)]
        sign*=(0 if r==(0,) else (1 if r==(1,) else -1))**h
    return sign

def hard(n):
    q=1<<(n.bit_length()-1)
    return 3*q<=2*n<7*q//2 if q>=4 else False

def main():
    counts=Counter(); examples=[]; cross=[]
    for s in range(3,502,2):
        n=s*s
        for p0 in sp.primerange(3,50):
            p=int(p0)
            if p>n:continue
            q=p;e=1
            while q*p<=n:q*=p;e+=1
            m=n//q
            if m<2:continue
            a,B,sg,moves=boundary(n,p,m)
            assert a==independent(n,p,m),(n,p,m,a)
            counts['checks']+=1
            if a==0:counts['zeros']+=1;continue
            if not B:
                counts['closed']+=1
                if a==-1:
                    counts['closed_negative']+=1
                    if hard(n) and len(examples)<12:examples.append((s,p,e,m,moves))
                    if any(canonical(f,p)[0]!=canonical(g,p)[0] for f,g,_,_ in moves):
                        counts['cross_negative']+=1
                        if hard(n) and len(cross)<5:cross.append((s,p,e,m,moves))
    assert sp.jacobi_symbol(15,(1<<281)-1)==-1
    assert 2*281+1>841//2 and 841%281==279 and hard(841)
    print(counts);print('hard-quarter closed negative:',examples);print('hard-quarter cross negative:',cross)
if __name__=='__main__':main()
