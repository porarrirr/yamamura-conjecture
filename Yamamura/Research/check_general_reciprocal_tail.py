"""Exact checks for the general dyadic reciprocal-tail norm candidate."""
from math import lcm, gcd
import sympy as S
from functools import lru_cache
x=S.Symbol('x')

def trim(a):
    while a and not a[-1]: a.pop()
    return a

def rem(a,b,p):
    a=trim(list(a)); inv=pow(b[-1],-1,p)
    while len(a)>=len(b):
        j=len(a)-len(b); c=a[-1]*inv%p
        for i,v in enumerate(b): a[j+i]=(a[j+i]-c*v)%p
        trim(a)
    return a

def mul(a,b,p):
    if not a or not b: return []
    c=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b): c[i+j]=(c[i+j]+u*v)%p
    return trim(c)

def power(a,k,b,p):
    c=[1]
    while k:
        if k&1: c=rem(mul(c,a,p),b,p)
        a=rem(mul(a,a,p),b,p); k//=2
    return c

def resultant(a,b,p):
    a,b=trim(list(a)),trim(list(b)); v=1
    while b and len(b)>1:
        m,n=len(a)-1,len(b)-1
        if m<n:
            if m*n%2:v=-v
            a,b=b,a;continue
        r=rem(a,b,p)
        if not r:return 0
        if m*n%2:v=-v
        v=v*pow(b[-1],m-len(r)+1,p)%p
        a,b=b,r
    return v*pow(b[0],len(a)-1,p)%p if b else 0

@lru_cache(None)
def tail(t):
    L=lcm(*range(1,t+1)); return L,[L//k for k in range(1,t+1)]

@lru_cache(None)
def phi(h):return S.Poly(S.cyclotomic_poly(h,x),x)

def norm_poly(t,h,u):
    L,c=tail(t); a=[0]*h
    for k,v in enumerate(c,1):
        a[k%h]+=v;a[(u-k)%h]+=v
    return S.Poly.from_list(a[::-1],x)

def check_norms():
    total=zero=0; zeros=[]; norm_count=0
    for t in range(1,33):
        L,c=tail(t); J=1<<(t.bit_length()-1); B=2*sum(c)
        for h in range(3,52,2):
            for u in range(1,h):
                if gcd(u,h)!=1:continue
                P=norm_poly(t,h,u);R=P.rem(phi(h));total+=1
                if R.is_zero:
                    zero+=1; zeros.append((t,h,u))
                    assert (t,h,u)==(2,3,1)
                if h<=17 and t<=10 and not R.is_zero:
                    N=abs(int(phi(h).resultant(P)));norm_count+=1
                    assert 0<N<=B**phi(h).degree()
                    if (u-2*J)%h:assert N%2
                    elif h!=3:assert (N//2**phi(h).degree())%2==1 and N%2**phi(h).degree()==0
    assert (total,norm_count,zeros)==(17344,639,[(2,3,1)])
    print('cyclotomic remainder checks',total,'exact norms',norm_count,'zeros',zeros)

def band_res(p,d,t):
    m=p-1-t;b=[pow(j,-1,p) for j in range(1,m+1)]
    def geom(k):
        if k==0:return [1],[]
        a,g=geom(k//2); ag=rem(mul(a,g,p),b,p)
        c=[0]*max(len(g),len(ag))
        for i,v in enumerate(g):c[i]=v
        for i,v in enumerate(ag):c[i]=(c[i]+v)%p
        a=rem(mul(a,a,p),b,p);g=trim(c)
        if k%2:
            c=[0]*max(len(g),len(a))
            for i,v in enumerate(g):c[i]=v
            for i,v in enumerate(a):c[i]=(c[i]+v)%p
            g=trim(c);a=rem(mul(a,[0,1],p),b,p)
        return a,g
    _,g=geom(d)
    if not g:return 0
    return pow(b[-1],d-len(g),p)*resultant(b,g,p)%p

@lru_cache(None)
def order(p,h):return int(S.n_order(p,h))

def eligible(p,d,t):
    m=p-1-t; C=2*sum(tail(t)[1]); out=[]
    for h in S.divisors(d)[1:]:
        f=order(p,h)
        if f>m-1:continue
        if f%2 or pow(p,f//2,h)!=h-1:return None
        I=int(S.totient(h))//f
        J=1<<(t.bit_length()-1)
        B=C//2 if (p-2*J)%h==0 else C
        if p<=B**I:return None
        out.append((h,f,I,B))
    return out

def check_band():
    count=0
    for p in S.primerange(5,35):
        for t in range(1,min(6,p-2)):
            for d in range(3,46,2):
                if d%p==0:continue
                m=p-1-t
                G=S.Poly(sum(x**k for k in range(d)),x,modulus=p)
                H=S.Poly(sum(pow(k,-1,p)*x**k for k in range(1,m+1)),x,modulus=p)
                assert band_res(p,d,t)==int(G.resultant(H))%p
                count+=1
    assert count==835
    print('independent direct resultants',count)
    witnesses=[]; pairs=0; neg=0
    for p in S.primerange(23,160):
        for t in (3,4,5,6):
            if p<=t+2:continue
            for s in range(3,3002,2):
                d=s*s
                if d%p==0:continue
                q=p
                while q*p<=d:q*=p
                if d//q!=p-1-t:continue
                E=eligible(p,d,t)
                if not E:continue
                if sum(tail(t)[1])%p==0:continue
                v=band_res(p,d,t);assert v,(p,t,s,E)
                pairs+=1
                if pow(v,(p-1)//2,p)==p-1:
                    neg+=1
                    if len(witnesses)<20:witnesses.append((p,t,s,v,E))
    assert (pairs,neg)==(37,21)
    print('eligible pairs',pairs,'nonresidues',neg,'first witnesses',witnesses)

def check_two_prime_seeds():
    for p,q,j,t,v,expected in [(83,3,4,3,14,[1,4,14,25,34]),(127,5,3,3,97,[1,4,12,105])]:
        m=p-1-t; d=q**(2*j)
        B=S.Poly(sum(pow(k,-1,p)*x**(k-1) for k in range(1,m+1)),x,modulus=p)
        deg=sorted(f.degree() for f,e in B.factor_list()[1] for _ in range(e))
        assert deg==expected
        M=lcm(*(p**f-1 for f in deg)); a=0
        while M%q==0:M//=q;a+=1
        assert a==1 and a<=2*j and S.n_order(p,q*q)==q*(q-1)
        assert pow(v,(p-1)//2,p)==p-1 and band_res(p,d,t)==v
        X=S.Poly(x,x,modulus=p); one=S.Poly(1,x,modulus=p); zero=S.Poly(0,x,modulus=p)
        def geom(k):
            if not k:return one,zero
            a,g=geom(k//2);g=(g*(one+a)).rem(B);a=(a*a).rem(B)
            return ((a*X).rem(B),(g+a).rem(B)) if k%2 else (a,g)
        _,G=geom(d)
        assert pow(int(B.LC())%p,d-1-G.degree(),p)*int(B.resultant(G))%p==v
        print('two-prime seed',p,q,j,'degrees',deg,'cofactor modulus bits',M.bit_length(),'residue',v)

if __name__=='__main__':
    check_norms();check_band();check_two_prime_seeds()
