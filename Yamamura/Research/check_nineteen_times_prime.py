"""Verify full F_19 norm primality and correctly scoped harmonic-norm reductions.

Python 3.13.5, SymPy 1.14.0. No probabilistic primality assumption in verify().
The search uses probable-prime screening only to find candidate certificates.
Run: python3 Yamamura/Research/check_nineteen_times_prime.py
"""
import json
import math
import sympy as s

N = 1094412402695090195017201330857659493141972499979233600293692502957611066151021151479321399162761958551141246689195520271855197880767724613603367975107
J = {3:0,4:1728,7:-3375,8:8000,11:-32768,19:-884736,43:-884736000,67:-147197952000,163:-262537412640768000}

def corn(n,d):
    if s.jacobi_symbol(-d,n)!=1:
        return []
    rr=int(s.sqrt_mod(-d,n))
    out=set()
    for mod in [n,4*n]:
        for r in set((rr,n-rr)):
            for x in ([r] if mod==n else [r+i*n for i in range(4)]):
                if (x*x+d)%mod:
                    continue
                a,b=mod,x
                while b*b>mod:
                    a,b=b,a%b
                y2,rem=divmod(mod-b*b,d)
                if rem:
                    continue
                y=math.isqrt(y2)
                if y*y!=y2:
                    continue
                t,v=(2*b,2*y) if mod==n else (b,y)
                out|={t,-t}
                if d==3:
                    out|={(t+3*v)//2,-(t+3*v)//2,(t-3*v)//2,-(t-3*v)//2}
                if d==4:
                    out|={2*v,-2*v}
    return out

def add(P,Q,a,n):
    if P is None:
        return Q
    if Q is None:
        return P
    x,y=P
    u,v=Q
    if x==u:
        if (y+v)%n==0:
            return None
        k=(3*x*x+a)*pow(2*y,-1,n)%n
    else:
        k=(v-y)*pow(u-x,-1,n)%n
    z=(k*k-x-u)%n
    return z,(k*(x-z)-y)%n

def mul(k,P,a,n):
    R=None
    while k:
        if k&1:
            R=add(R,P,a,n)
        k//=2
        if k:
            P=add(P,P,a,n)
    return R

def point(n,a,b):
    for x in range(1,50):
        z=(x*x*x+a*x+b)%n
        if s.jacobi_symbol(z,n)==1:
            return x,int(s.sqrt_mod(z,n))
    return None

def gen(n):
    # These searches are not proof steps: verification below does not call
    # isprime, sqrt_mod, factorint, or a complex multiplication theorem.
    if n<2**64:
        if s.isprime(n):
            return {'n':str(n),'method':'leaf'}
        return None
    for lim in [1000,10000]:
        f=s.factorint(n-1,limit=lim)
        for q in f:
            if q*q>n and s.isprime(q):
                for a in range(2,100):
                    if pow(a,n-1,n)==1 and math.gcd(pow(a,(n-1)//q,n)-1,n)==1:
                        sub=gen(int(q))
                        if sub:
                            return {'n':str(n),'method':'pocklington','a':a,'q':sub}
        for d,j in J.items():
            for t in corn(n,d):
                m=n+1-t
                f=s.factorint(m,limit=lim)
                for q in f:
                    q=int(q)
                    if q <= (math.isqrt(math.isqrt(n))+2)**2 or not s.isprime(q) or q>=n:
                        continue
                    for twist in range(1,20):
                        if d==3:
                            a,b=0,twist
                        elif d==4:
                            a,b=twist,0
                        else:
                            k=j*pow(1728-j,-1,n)%n
                            a,b=3*k*twist**2%n,2*k*twist**3%n
                        if math.gcd(4*a**3+27*b*b,n)!=1:
                            continue
                        P=point(n,a,b)
                        if P is None:
                            continue
                        try:
                            Q=mul(m//q,P,a,n)
                            if Q is None or mul(q,Q,a,n) is not None:
                                continue
                        except ValueError:
                            continue
                        sub=gen(q)
                        if sub:
                            return {'n':str(n),'method':'ec','a':str(a),'b':str(b),'Q':list(map(str,Q)),'q':sub}
    return None

def trial(n):
    return n>=2 and all(n%d for d in range(2,math.isqrt(n)+1))

def lucas(n,factors,a):
    assert math.prod(p**e for p,e in factors.items())==n-1
    assert pow(a,n-1,n)==1
    assert all(math.gcd(pow(a,(n-1)//p,n)-1,n)==1 for p in factors)

def verify(c):
    n=int(c['n'])
    assert n>2 and n%2
    if c['method']=='leaf':
        assert n==1164695391109542421
        fs={2:1,3:2,7:1,13:1,17:1,4733:1,1818347:1}
        assert all(trial(p) for p in fs)
        lucas(239649257429947,fs,2)
        lucas(n,{2:2,3:5,5:1,239649257429947:1},2)
        return 1
    q=int(c['q']['n'])
    assert 2<q<n
    count=verify(c['q'])
    if c['method']=='pocklington':
        a=c['a']
        assert (n-1)%q==0 and q*q>n
        assert pow(a,n-1,n)==1
        assert math.gcd(pow(a,(n-1)//q,n)-1,n)==1
    else:
        assert c['method']=='ec'
        a,b=int(c['a']),int(c['b'])
        x,y=map(int,c['Q'])
        assert 0<=x<n and 0<=y<n
        assert math.gcd(n,6*(4*a**3+27*b*b))==1
        assert (y*y-x**3-a*x-b)%n==0
        assert q>(math.isqrt(math.isqrt(n))+2)**2
        # All affine denominators encountered must be units modulo n.
        # Thus this scalar multiplication is valid over every prime divisor.
        assert mul(q,(x,y),a,n) is None
    return count+1

def bareiss(A):
    A=[r[:] for r in A]
    n=len(A)
    prev,sign=1,1
    for i in range(n-1):
        j=next((j for j in range(i,n) if A[j][i]),None)
        if j is None:
            return 0
        if i!=j:
            A[i],A[j]=A[j],A[i]
            sign=-sign
        pivot=A[i][i]
        for j in range(i+1,n):
            for k in range(i+1,n):
                v,r=divmod(pivot*A[j][k]-A[j][i]*A[i][k],prev)
                assert r==0
                A[j][k]=v
            A[j][i]=0
        prev=pivot
    return sign*A[-1][-1]

def witness(n,p):
    assert n%p and trial(p)
    b=n
    while b>=p:
        b//=p
    x=s.Symbol('x')
    H=s.Poly(sum(pow(k,-1,p)*x**k for k in range(1,b+1)),x,modulus=p).monic()
    one=s.Poly(1,x,modulus=p)
    z=s.Poly(x,x,modulus=p)%H
    R,T=one,one*0
    A,B=z,one
    a=n
    while a:
        if a&1:
            T=(T+R*B)%H
            R=(R*A)%H
        a//=2
        if a:
            B=(B+A*B)%H
            A=A*A%H
    r=int(H.resultant(T))%p*n%p
    return b,r,pow(r,(p-1)//2,p)

def check_full_F19_norm():
    L=math.lcm(*range(1,20))
    a=[L+L//19]+[L//k for k in range(1,19)]
    cols=[]
    for j in range(18):
        v=[0]*19
        for i,c in enumerate(a):
            v[(i+j)%19]+=c
        cols.append([v[i]-v[18] for i in range(18)])
    assert bareiss(list(map(list,zip(*cols))))==N
    assert sum(a)==3*191*1847609
    assert trial(191) and trial(1847609)
    x=s.Symbol('x')
    G=s.Poly(sum(x**i for i in range(19)),x)
    A=s.Poly(L+sum(L//k*x**k for k in range(1,20)),x)
    assert int(G.resultant(A))==N
    assert int(A.eval(1))==3*191*1847609
    c=gen(N)
    assert c and int(c['n'])==N
    print('verified certificate nodes:',verify(c))
    # Print the full certificate for independent replay.
    print(json.dumps(c))
    for q,p,b,r in [(3,5,2,2),(7,5,1,3),(11,7,4,5),(19,29,12,26),(191,3,1,2),(N,5,2,3)]:
        assert witness(19*q,p)==(b,r,p-1)
        if q!=N:
            n=19*q
            G=s.Poly(sum(x**i for i in range(n)),x,modulus=p)
            P=1
            while P*p<=n:
                P*=p
            A=s.Poly(sum(pow(k,-1,p)*x**(k*P) for k in range(1,n//P+1)),x,modulus=p)
            actual=int(G.resultant(A))*n%p
            assert pow(actual,(p-1)//2,p)==p-1
        print('witness:',q,p,b,r)
    print('full F_19 norm certificate and six individual local witnesses verified (NOT a complete fixed-multiplier proof)')

# For the fixed-multiplier theorem, the correct polynomial is H_m=F_m-1.
# The constant term disappears when multiplying F_(mq) by q.
C17=3291855217788766371403458060280556940111412747926432915710440592268574534806293525363272708840687106737151
C19=5942761558389119099738222614496341082845168296500575080811434287831046452970329140954284139920116733022395610793688507947842275746156709289

def check_harmonic_norms():
    x=s.Symbol('x')
    for m,Hfact,Pfact,C in [
        (17,{37:1,1138979:1},{647:1,17443:1},C17),
        (19,{3:1,37:1,7440427:1},{93788553883:1},C19),
    ]:
        L=math.lcm(*range(1,m+1))
        a=[L//m]+[L//k for k in range(1,m)]
        cols=[]
        for j in range(m-1):
            v=[0]*m
            for i,c in enumerate(a):
                v[(i+j)%m]+=c
            cols.append([v[i]-v[m-1] for i in range(m-1)])
        expected=C*math.prod(p**e for p,e in Pfact.items())
        assert bareiss(list(map(list,zip(*cols))))==expected
        G=s.Poly(sum(x**i for i in range(m)),x)
        H=s.Poly(sum(L//k*x**k for k in range(1,m+1)),x)
        assert int(G.resultant(H))==expected
        assert sum(a)==math.prod(p**e for p,e in Hfact.items())
        assert all(trial(p) for p in set(Hfact)|set(Pfact))
        assert pow(2,C-1,C)!=1
    cases=[(17,5,13,6,5),(17,13,19,11,10),(17,17,7,5,5),(17,37,7,1,6),
           (19,3,5,2,2),(19,7,5,1,3),(19,11,7,4,5),(19,19,29,12,26),
           (19,7440427,5,2,3),(19,93788553883,5,2,2)]
    for m,q,p,b,r in cases:
        assert trial(q)
        assert witness(m*q,p)==(b,r,p-1)
    T=10**8
    flags=bytearray([1])*(T//2)
    flags[0]=0
    for p in range(3,math.isqrt(T)+1,2):
        if flags[p//2]:
            i=p*p//2
            flags[i::p]=bytes((len(flags)-1-i)//p+1)
    count=1
    assert C17%2 and C19%2
    for i,f in enumerate(flags):
        if f:
            p=2*i+1
            count+=1
            assert C17%p and C19%p
    assert count==5761455
    print('harmonic norms and ten witnesses verified; no residual prime factors <=',T)

if __name__=='__main__':
    check_harmonic_norms()
    check_full_F19_norm()

