"""Exact actual real relative-norm matching; Python 3 + SymPy."""
from functools import reduce
from math import gcd, lcm, prod
from sympy import Matrix, Poly, symbols, resultant, isprime
from sympy.matrices.normalforms import hermite_normal_form

X = symbols('X')

def cyc_mul(a,b):
    n=len(a); out=[0]*n
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y: out[(i+j)%n]+=x*y
    return out

def tpoly(j):
    a,b=Poly(2,X),Poly(X,X)
    for _ in range(j): a,b=b,Poly(X,X)*b-a
    return a

def real_poly(v):
    q=len(v); g=(q-1)//2
    assert all(v[j]==v[-j] for j in range(1,q))
    return Poly(v[0],X)+sum((v[j]*tpoly(j) for j in range(1,g+1)),Poly(0,X))

def field(q):
    g=(q-1)//2
    return Poly(1,X)+sum((tpoly(j) for j in range(1,g+1)),Poly(0,X))

def actual(q):
    n=q*q; L=lcm(*range(1,n+1)); a=[0]*n; a[0]=L
    for i in range(1,n+1): a[i%n]+=L//i
    B=cyc_mul(a,[a[-i%n] for i in range(n)])
    lower=[sum(B[j::q]) for j in range(q)]
    c=[1]+[0]*(n-1)
    for k in range(q):
        v=[0]*n
        for i,b in enumerate(B): v[(i*(1+k*q))%n]=b
        c=cyc_mul(c,v)
    assert all(c[r+j*q]==c[r] for r in range(1,q) for j in range(q))
    P=field(q)
    return P,real_poly(lower).rem(P),real_poly(c[::q]).rem(P)

def multmat(a,P):
    g=P.degree(); return Matrix(g,g,lambda i,j:(a*Poly(X**j,X)).rem(P).nth(i))

def ideal_norm(a,b,P):
    H=hermite_normal_form(multmat(a,P).row_join(multmat(b,P)))
    return abs(int(H.det()))

def match(q,P,a,c):
    u=abs(int(multmat(a,P).det())); v=abs(int(multmat(c,P).det()))
    cs=[ideal_norm(a.compose(tpoly(s)).rem(P),c,P) for s in range(1,(q+1)//2)]
    M=lcm(*cs)
    assert gcd(u,v)%M==0
    # Shared support, without factoring gcd(u,v).
    d=gcd(u,v)
    while d>1:
        h=gcd(d,M); assert h>1; d//=h
    return u,v,M,cs

def direct(q):
    n=q*q; L=lcm(*range(1,n+1))
    A=Poly(L+sum((L//i)*X**i for i in range(1,n+1)),X)
    p1=Poly(sum(X**i for i in range(q)),X)
    p2=Poly(sum(X**(q*i) for i in range(q)),X)
    return tuple(abs(int(resultant(P,A.rem(P)))) for P in (p1,p2))

def split_row(q,p,w):
    n=q*q; g=(q-1)//2
    assert isprime(p) and p>n and pow(w,n,p)==1 and pow(w,q,p)!=1
    inv=[0]+[pow(i,-1,p) for i in range(1,n+1)]
    values=[]
    for i in range(n):
        z=pow(w,i,p); v=0
        for j in range(n,0,-1): v=(v+inv[j])*z%p
        values.append((v+1)%p)
    B=[values[i]*values[-i%n]%p for i in range(n)]
    a={e:B[q*e] for e in range(1,g+1)}
    c={e:prod(B[e+j*q] for j in range(q))%p for e in a}
    def canon(x): return min(x%q,-x%q)
    complex_pairs=sum(values[q*i]==values[j] for i in range(1,q) for j in range(1,n) if j%q)
    real_pairs=sum(B[q*i]==B[j] for i in a for j in range(1,(n+1)//2) if j%q)
    hits={s:sum(c[e]==a[canon(s*e)]==0 for e in a) for s in a}
    assert bool(max(hits.values()))==bool(0 in a.values() and 0 in c.values())
    return complex_pairs,real_pairs,max(hits.values())

if __name__=='__main__':
    for q in (3,5,7):
        P,a,c=actual(q);u,v,M,cs=match(q,P,a,c)
        assert (u,v)==direct(q)
        assert M==1
        print('actual',q,u.bit_length(),v.bit_length(),M,cs)
    # Synthetic split control: not harmonic. At p=29 the three real roots
    # of Phi_7^+ are distinct. Choose two simple lower zeros and one upper
    # zero of depth two, so the matched depth is strictly below gcd depth.
    q=7;p=29;P=field(q);roots=[r for r in range(p) if int(P.eval(r))%p==0]
    assert len(roots)==3
    a=Poly((X-roots[0])*(X-roots[1]),X);c=Poly((X-roots[2])**2,X)
    u,v,M,cs=match(q,P,a,c)
    def vp(z):
        k=0
        while z%p==0: z//=p;k+=1
        return k
    assert vp(u)==vp(v)==2 and vp(M)==1
    print('synthetic',roots,cs,vp(u),vp(v),vp(M))
    rows=[(5,151,148),(5,601,128),(7,197,16),(7,491,42),(29,10093,4096),(29,33641,9880),(5,701,124)]
    for q,p,w in rows:
        row=split_row(q,p,w);assert row[2]==0
        print('split',q,p,row)
    assert split_row(29,33641,9880)[:2]==(1,1)
    print('PASS')
