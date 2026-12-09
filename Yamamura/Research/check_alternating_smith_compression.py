from math import gcd, isqrt, lcm, prod
from itertools import product
from random import Random
import sympy as S
from sympy.matrices.normalforms import smith_normal_form
x=S.Symbol('x')

def invariants(M):
    B=smith_normal_form(M,domain=S.ZZ)
    return [abs(int(B[i,i])) for i in range(B.rows)]

def compression(a):
    numerator=prod(a[::-2]); denominator=prod(a[-2::-2]); assert numerator%denominator==0
    return numerator//denominator

def exact(n):
    L=lcm(*range(1,n+1))
    A=S.Poly(L+sum((L//i)*x**i for i in range(1,n+1)),x,domain=S.ZZ)
    mats=[];P=1;inv=[]
    for d in S.divisors(n)[1:]:
        g=S.Poly(S.cyclotomic_poly(d,x),x,domain=S.ZZ);v=A.rem(g);cols=[]
        for i in range(g.degree()):
            cols.append([v.nth(j) for j in range(g.degree())]);v=(v*S.Poly(x,x,domain=S.ZZ)).rem(g)
        mat=S.Matrix(cols).T;mats.append(mat);P*=abs(int(mat.det(method='domain-ge')));inv.append(invariants(mat))
    a=invariants(S.diag(*mats));K=compression(a)
    assert prod(a)==P and P%K==0 and isqrt(P//K)**2==P//K and a[-1]%K==0
    Z=[[prod(gcd(t,u) for t in aa for u in bb) for bb in inv] for aa in inv]
    H=prod(z for row in Z for z in row)
    cuts=[prod(Z[i][j] for i in range(len(inv)) for j in range(len(inv)) if b[i] and not b[j]) for b in product([0,1],repeat=len(inv))]
    C=lcm(*cuts);assert H%C**4==0;E=H//C**4
    assert E%K==0 and isqrt(isqrt(E//K))**4==E//K
    Kblocks=prod(compression(v) for v in inv); assert Kblocks%K==0 and isqrt(Kblocks//K)**2==Kblocks//K
    print('exact',n,'P digits',len(str(P)),'E digits',len(str(E)),'K digits',len(str(K)),'strict',E>K)

def hard_control():
    n=13225;p=11;e=3;k=3;M=p**k
    H=S.Poly(sum(pow(i,-1,p)*x**i for i in range(1,10)),x,modulus=p)
    a=S.Poly(x,x,modulus=p);z=S.Poly(1,x,modulus=p);r=n
    while r:
        if r&1:z=(z*a).rem(H)
        a=(a*a).rem(H);r//=2
    assert H.gcd(z-1)==S.Poly(x*x-x+5,x,modulus=p)
    vals=[];residues=[];lifts=[]
    for t in (3,9):
        assert pow(t,5,p)==1 and t!=1
        z=next(u for u in range(t,M,p) if pow(u,5,M)==1)
        A=p**e; coefs=[0]*5;coefs[0]=A
        for i in range(1,n+1):
            v=0;b=i
            while b%p==0:b//=p;v+=1
            if e-v>=k:continue
            c=p**(e-v)*pow(b,-1,M)%M
            A=(A+c*pow(z,i,M))%M;coefs[i%5]=(coefs[i%5]+c)%M
        assert A==sum(c*pow(z,i,M) for i,c in enumerate(coefs))%M
        v=0;b=A;assert b
        while b%p==0:b//=p;v+=1
        vals.append(v);residues.append(A);lifts.append(z)
    assert vals==[1,2] and residues==[1023,242] and lifts==[124,735]
    M=p**4;coefs=[p**e,0,0,0,0]
    for i in range(1,n+1):
        b=i;v=0
        while b%p==0:b//=p;v+=1
        coefs[i%5]=(coefs[i%5]+p**(e-v)*pow(b,-1,M))%M
    rr=int(S.resultant(sum(c*x**i for i,c in enumerate(coefs)),S.cyclotomic_poly(5,x),x))%M
    assert rr%p**3==0 and rr!=0
    b=[sum(v>=j for v in vals) for j in (1,2)]
    assert b==[2,1] and sum(t*t for t in b)==5 and sum(t%2 for t in b)==1
    print('hard',n,p,'roots',lifts,'residues',residues,'resultant mod p^4',rr,'E,K exponents',5,1)

if __name__=='__main__':
    for n in [9,25]:exact(n)
    hard_control()
    rng=Random(397)
    for _ in range(1000):
        rows=[sorted([rng.randrange(8) for _ in range(4)],reverse=True) for _ in range(4)]
        total=[sum(z) for z in zip(*rows)]
        o=sum(t%2 for t in total)
        E=min(sum(sum(s*t for s,t in zip(sign,z))**2 for z in zip(*rows)) for sign in product([-1,1],repeat=4))
        assert E>=o and (E-o)%4==0
        exps=sorted([sum(t>=i for t in row) for row in rows for i in range(1,8)])
        assert sum(exps[::-2])-sum(exps[-2::-2])==o
    print('1000 profile cases passed; SymPy',S.__version__)
