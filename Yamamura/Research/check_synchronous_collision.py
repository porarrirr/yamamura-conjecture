from collections import Counter
from itertools import combinations, product
from math import gcd, lcm, prod
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form
from sympy.polys.domains import ZZ


def split_rows(n, p, g, power=1):
    assert sp.isprime(p) and p > n and (p-1) % n == 0
    assert pow(g,n,p)==1 and all(pow(g,n//int(q),p)!=1 for q in sp.factorint(n))
    mod=p**power
    if power>1:
        for k in range(1,power):
            h=p**k
            g += h*((-(pow(g,n,h*p)-1)//h)*pow(n*pow(g,n-1,p),-1,p)%p)
    coeff=[pow(j,-1,mod) for j in range(n,0,-1)]
    a=[]
    for i in range(n):
        z=pow(g,i,mod); v=0
        for c in coeff: v=(v+c)*z%mod
        a.append((1+v)%mod)
    b=[a[i]*a[-i]%mod for i in range(n)]
    ds=[int(d) for d in sp.divisors(n) if d>1]
    groups={d:[i for i in range(1,n) if n//gcd(n,i)==d] for d in ds}
    return a,b,groups


def row(a,b,groups,d,e):
    X,Y=groups[d],groups[e]
    def count(f):
        c=Counter(f(j) for j in Y)
        return sum(c[f(i)] for i in X)
    return count(lambda i:a[i]),count(lambda i:b[i])//4,count(lambda i:(a[i],b[i]))


def multiplication(n,d):
    x=sp.Symbol('x'); phi=sp.Poly(sp.cyclotomic_poly(d,x),x); h=phi.degree()
    C=sp.zeros(h)
    for i in range(h-1): C[i+1,i]=1
    for i in range(h): C[i,h-1]=-phi.nth(i)
    L=lcm(*range(1,n+1)); I=sp.eye(h)
    def evaluate(Z):
        A=sp.zeros(h)
        for j in range(n,0,-1): A=(A+(L//j)*I)*Z
        return A+L*I
    A=evaluate(C); B=A*evaluate(C**(d-1))
    return A,B


def exact_index(n,d,e):
    A,B=multiplication(n,d); C,D=multiplication(n,e)
    I,J=sp.eye(A.rows),sp.eye(C.rows)
    alpha=sp.kronecker_product(A,J); beta=sp.kronecker_product(I,C)
    delta=alpha-beta; lam=sp.kronecker_product(B,J)-sp.kronecker_product(I,D)
    def index(M):
        S=smith_normal_form(M,domain=ZZ)
        return prod(abs(int(S[i,i])) for i in range(M.rows))
    T=index(delta.row_join(lam)); Z=index(alpha.row_join(beta))
    assert T>0 and Z>0 and T%Z==0
    assert int(delta.det())%T==0 and int(lam.det())%T==0
    return T.bit_length(),Z.bit_length()


def vcap(x,p,k):
    if x==0:return k
    v=0
    while v<k and x%p==0: x//=p; v+=1
    return v


def check_depth(n,p,g,k):
    a,b,G=split_rows(n,p,g,k); mod=p**k; count=0
    for d,e in combinations(G,2):
        for i,j in product(G[d],G[e]):
            u=min(vcap(a[i],p,k),vcap(a[j],p,k))
            x=vcap((a[i]-a[j])%mod,p,k)
            y=vcap((a[-i]-a[-j])%mod,p,k)
            t=min(x,vcap((b[i]-b[j])%mod,p,k))
            assert t==u+min(x-u,y)
            count+=1
    return count


if __name__=='__main__':
    assert 3*256//2 <= 441 < 7*256//4
    a,b,G=split_rows(441,883,4)
    for d,e,expected in [(21,49,(1,1,0)),(7,441,(1,1,0)),(63,147,(3,3,0))]:
        assert row(a,b,G,d,e)==expected
    assert row(*split_rows(841,33641,9880),29,841)==(1,1,0)
    total=check_depth(441,883,4,2)+check_depth(25,601,128,3)
    print('split depth pair checks:',total)
    for args in [(9,3,9),(15,3,5)]:
        print('exact tensor index bits',args,exact_index(*args))
    print('PASS')
