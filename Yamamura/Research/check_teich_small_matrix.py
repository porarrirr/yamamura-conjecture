import sympy as S
from itertools import product
X=S.Symbol('x')
def pol(c): return S.Poly(c,X,domain=S.ZZ)
def modpoly(f,p):return f.set_modulus(p)
def lift(f):return pol(f.as_expr())
def coeffs(f,d):return [int(f.nth(i)) for i in range(d)]
def valuation(v,p):
    assert v
    t=0
    while v%p==0:v//=p;t+=1
    return t

def modp(f,p):return pol(sum((int(c)%p)*X**i[0] for i,c in f.terms()))

def tame_poly(n,p,e,r,t):
    M=p**t; a=[0]*r;a[0]=p**e%M
    for k in range(max(0,e-t+1),e+1):
        w=p**k; c=p**(e-k)
        for j in range(1,n//w+1):
            if j%p:a[(j*w)%r]=(a[(j*w)%r]+c*pow(j,-1,M))%M
    return pol(sum(v*X**i for i,v in enumerate(a)))

def direct(n,p,e,r,t):
    M=p**t;a=[0]*r;a[0]=p**e%M
    for j in range(1,n+1):
        k=valuation(j,p);a[j%r]=(a[j%r]+p**(e-k)*pow(j//p**k,-1,M))%M
    return pol(sum(v*X**i for i,v in enumerate(a)))

def teich(g,p,t,r):
    from math import lcm
    M=p**t;d=g.degree()
    if not d:return pol(0)
    J=lcm(*range(1,d+1));J*=max(1,(t-1+J-1)//J)
    def power(x,k):
        v=pol(1)
        while k:
            if k%2:v=modp((v*x).rem(g),M)
            x=modp((x*x).rem(g),M);k//=2
        return v
    z=pol(X).rem(g)
    for _ in range(J):z=power(z,p)
    assert power(z,r)==pol(1) and modpoly(z,p)==modpoly(pol(X),p).rem(modpoly(g,p))
    return z

def evaluate(B,z,g,M):
    if not g.degree():return pol(0)
    v=pol(0)
    for c in B.all_coeffs():v=modp((v*z+pol(c)).rem(g),M)
    return v

def mul_matrix(B,g,M):
    d=g.degree(); out=[];v=B.rem(g)
    for _ in range(d):
        out.append([a%M for a in coeffs(v,d)]);v=modp((v*pol(X)).rem(g),M)
    return [list(row) for row in zip(*out)]

def signature(A,p,t):
    # valuation and unit modulo p, if every elementary divisor has valuation < t
    M=p**t;A=[row[:] for row in A];d=len(A);v=0;u=1;maxv=0
    for i in range(d):
        candidates=[(valuation(A[j][k],p),j,k) for j in range(i,d) for k in range(i,d) if A[j][k]]
        if not candidates:return None
        z,j,k=min(candidates);maxv=max(maxv,z);v+=z
        if j!=i:A[i],A[j]=A[j],A[i];u=-u
        if k!=i:
            for row in A:row[i],row[k]=row[k],row[i]
            u=-u
        q=p**z; unit=A[i][i]//q;u=u*unit%p
        for j in range(i+1,d):
            assert A[j][i]%q==0
            c=(A[j][i]//q)*pow(unit,-1,M//q)%(M//q)
            for k in range(i,d):A[j][k]=(A[j][k]-c*A[i][k])%M
            assert A[j][i]==0
    return v,u%p,maxv

def check(n,p,t,ram=False):
    e=0;tmp=n
    while tmp>=p:tmp//=p;e+=1
    assert e>=1
    a=valuation(n,p);P=p**a;r=n//P;m=n//p**e;M=p**t
    G=pol(sum(X**j for j in range(r))); H=modpoly(pol(sum((m*pow(j,-1,p)%p)*X**j for j in range(1,m+1))),p)
    gp=modpoly(G,p);g=gp.gcd(H).monic();c=gp.exquo(g)
    # Recover complement modulo H by division after a low-degree remainder.
    R=gp.rem(g*H); C=R.exquo(g)
    assert C==c.rem(H)
    comp=(int(H.resultant(C))%p)*pow(m,-c.degree(),p)*(-1)**(m*c.degree())%p
    # A mod p = H_m^(p^e); Frobenius fixes the scalar.
    B=tame_poly(n,p,e,r,t);assert B==direct(n,p,e,r,t)
    assert comp!=0
    gl=lift(g); z=teich(gl,p,t,r); E=evaluate(B,z,gl,M)
    sig=signature(mul_matrix(E,gl,M),p,t)
    if sig is None:return None
    v,u,h=sig; assert v>=0
    # Direct full tame multiplication, independent of splitting and Hensel.
    if r<=100:
        full=signature(mul_matrix(B,G,M),p,t)
        assert full==(v,u*comp%p,h), (n,p,t,sig,full,comp)
    # Independent exact determinant of integer-lifted small singular matrix.
    mat=mul_matrix(E,gl,M);det=int(S.Matrix(mat).det()) if mat else 1
    assert valuation(det,p)==v and det//p**v%p==u
    if ram:
        assert a>0 and t==e-a+2
        identity=int(B.eval(1))%M;assert identity
        assert valuation(identity,p)<t and h<t
    return (v,u*comp%p,h,g.degree(),e,a)

if __name__=='__main__':
    cases=[(9,5,2,False),(25,11,2,False),(49,19,2,False),(49,23,2,False),(81,7,2,False),(225,5,3,True),(12321,37,2,True),(1089,11,2,True)]
    for n,p,t,ram in cases:
        print(n,p,check(n,p,t,ram),flush=True)
    print('PASS',len(cases),'compressed versus full tame signatures')
