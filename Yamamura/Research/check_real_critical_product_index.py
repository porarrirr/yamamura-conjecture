from collections import Counter
from math import lcm, gcd
import sympy as sp
x,t=sp.symbols('x t')
def real_poly_from_symmetric(c):
    # c[k] coefficient of z^k for k>=0, symmetric Laurent polynomial
    a,b=sp.Poly(2,x),sp.Poly(x,x);out=sp.Poly(c[0],x)
    for k in range(1,len(c)):
        out+=c[k]*b
        a,b=b,sp.Poly(x,x)*b-a
    return out

def real_cyclo(d):
    f=sp.Poly(sp.cyclotomic_poly(d,x),x);h=f.degree()//2
    return real_poly_from_symmetric([f.nth(h+k) for k in range(h+1)])

def charpoly_in_quotient(f,g):
    m=f.degree(); a=g.rem(f);cols=[]
    for _ in range(m):
        cols.append([a.nth(j) for j in range(m)]);a=(a*sp.Poly(x,x)).rem(f)
    return sp.Poly(sp.Matrix(cols).T.charpoly(t).as_expr(),t)

def exact(q):
    n=q*q;L=lcm(*range(1,n+1));a=[L]+[L//j for j in range(1,n+1)]
    B=real_poly_from_symmetric([sum(a[j]*a[j+k] for j in range(n+1-k)) for k in range(n+1)])
    f,g=real_cyclo(q),real_cyclo(n)
    assert B.diff().rem(f*g).is_zero
    C,D=charpoly_in_quotient(f,B),charpoly_in_quotient(g,B)
    A=sp.Poly.from_list(a[::-1],x)
    for d,H in [(q,C),(n,D)]:
        cycl=sp.Poly(sp.cyclotomic_poly(d,x),x)
        assert abs(int(H.nth(0)))==abs(int(cycl.resultant(A.rem(cycl))))
        assert sp.gcd(H,H.diff()).degree()==0
    assert sp.gcd(C,D).degree()==0
    denom=abs(int(f.resultant(g)));assert denom==q**((q-1)//2)
    X=abs(int(C.resultant(D)));J,r=divmod(X,denom**3);assert r==0 and J>0
    assert J % gcd(abs(int(C.nth(0))),abs(int(D.nth(0)))) == 0
    M=1
    for p in sp.primerange(2,n+1):
        if n%p==0:continue
        e=p
        while e*p<=n:e*=p
        if n//e==1:M*=p
    N=f.degree()*g.degree()
    assert J % (M**N) == 0
    assert gcd(M,abs(int(C.nth(0)*D.nth(0))))==1
    print("stripped J bits",(J//M**N).bit_length(), "M",M,flush=True)
    print('exact',q,'real J bits',J.bit_length(),flush=True)

def counts(q,p,z):
    n=q*q;assert sp.isprime(p) and pow(z,n,p)==1 and pow(z,q,p)!=1
    inv=[0]+[pow(j,-1,p) for j in range(1,n+1)];vals=[]
    for i in range(n):
        a=pow(z,i,p);v=0
        for j in range(n,0,-1):v=(v*a+inv[j])%p
        vals.append((1+v*a)%p)
    lo=[i for i in range(1,n) if i%q==0];up=[i for i in range(1,n) if i%q]
    A=Counter(vals[i] for i in lo);B=Counter(vals[i] for i in up)
    rA=Counter(vals[i]*vals[-i]%p for i in lo if i<n-i);rB=Counter(vals[i]*vals[-i]%p for i in up if i<n-i)
    return sum(A[k]*B[k] for k in A),sum(rA[k]*rB[k] for k in rA),(A[0],B[0])
if __name__=='__main__':
    for q in (3,5,7):exact(q)
    for q,p,z,want in [(5,151,148,(1,0,(0,0))),(5,601,128,(1,0,(0,0))),(7,197,16,(1,0,(0,0))),(7,491,42,(1,0,(0,0))),(29,10093,4096,(4,1,(0,0))),(29,33641,9880,(1,1,(0,0))),(5,701,124,(0,1,(0,0)))]:
        assert counts(q,p,z)==want
        print('split',q,p,want,flush=True)
