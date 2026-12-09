from itertools import product
from math import gcd, isqrt, lcm
from sympy import Matrix, Poly, Symbol, cyclotomic_poly, resultant
from sympy.matrices.normalforms import hermite_normal_form

X = Symbol('X')

def square(n):
    return isqrt(n)**2 == n

def energy_profiles(a, b):
    j = lambda u,v: sum(min(x,y) for x in u for y in v)
    e = j(a,a)+j(b,b)-2*j(a,b)
    h = sum((sum(x>=t for x in a)-sum(y>=t for y in b))**2
            for t in range(1,max((*a,*b),default=0)+1))
    assert e == h and e >= abs(sum(a)-sum(b))
    assert (e-sum(a)-sum(b)) % 2 == 0
    oa,ob=sum(x%2 for x in a),sum(x%2 for x in b)
    assert ((oa-ob)**2 % 4 == 0) == ((sum(a)+sum(b)) % 2 == 0)
    return e

def cyclic_mul(a,b):
    n=len(a); c=[0]*n
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[(i+j)%n]+=x*y
    return c

def actual(q):
    n=q*q; m=(q-1)//2; L=lcm(*range(1,n+1))
    A=Poly(L+sum((L//i)*X**i for i in range(1,n+1)),X)
    v=[0]*n
    for i in range(n+1): v[i%n]+=int(A.nth(i))
    b=cyclic_mul(v,[v[-i%n] for i in range(n)])
    w=[1]+[0]*(n-1)
    for k in range(q):
        z=[0]*n
        for i,t in enumerate(b): z[(i*(1+k*q))%n]+=t
        w=cyclic_mul(w,z)
    assert all(w[r+j*q]==w[r] for r in range(1,q) for j in range(q))
    lo=[sum(b[j] for j in range(i,n,q)) for i in range(q)]
    hi=[w[i*q] for i in range(q)]
    T=[Poly(2,X),Poly(X,X)]
    for j in range(2,m+1): T.append(Poly(X,X)*T[-1]-T[-2])
    P=Poly(1,X)+sum(T[1:],Poly(0,X))
    def real(v):
        assert all(v[i]==v[-i%q] for i in range(q))
        return (Poly(v[0],X)+sum((v[j]*T[j] for j in range(1,m+1)),Poly(0,X))).rem(P)
    a,c=real(lo),real(hi)
    def mat(z):
        return Matrix(m,m,lambda i,j:(z*Poly(X**j,X)).rem(P).nth(i))
    def norm(z): return abs(int(mat(z).det()))
    def idx(z,t): return abs(int(hermite_normal_form(mat(z).row_join(mat(t))).det()))
    def J(z,t):
        res=1
        for k in range(1,m+1):
            conj=t.compose(T[k]).rem(P)
            res*=idx(z,conj)
        return res
    U,V=norm(a),norm(c)
    for d,val in [(q,U),(n,V)]:
        phi=Poly(cyclotomic_poly(d,X),X)
        assert val==abs(int(resultant(phi,A.rem(phi))))
    aa,cc,ac=J(a,a),J(c,c),J(a,c)
    assert ac==J(c,a) and ac**2 and (aa*cc)%ac**2==0
    E=aa*cc//ac**2
    assert aa%U==cc%V==0 and square(aa//U) and square(cc//V)
    assert square(E)==square(U*V)
    base=U*V//gcd(U,V)**2
    assert E%base==0 and square(E//base)
    print('actual q',q,'U,V bits',U.bit_length(),V.bit_length(),'E bits',E.bit_length(),'cross',ac,'square',square(E))

if __name__=='__main__':
    count=0
    for a in product(range(4),repeat=3):
        for b in product(range(4),repeat=3):
            energy_profiles(a,b); count+=1
    # equal total depth but distinct distributions: E at this p is nonzero even.
    assert energy_profiles((1,1,0),(0,0,2))==2
    print('profile pairs',count)
    for q in (3,5,7): actual(q)
