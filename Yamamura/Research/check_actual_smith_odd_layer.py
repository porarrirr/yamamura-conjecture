from itertools import product
from math import gcd,lcm,prod
from random import Random
from sympy import Matrix,Poly,Symbol,cyclotomic_poly,divisors,ZZ
from sympy.matrices.normalforms import smith_normal_form

def vp(x,p):
    k=0
    while x%p==0:
        k+=1;x//=p
    return k

def compress(columns):
    a=[x for c in columns for x in c]
    if len(a)%2:a=[1]+a
    for i in range(1,len(a)):
        for j in range(i,0,-1):
            u,v=a[j-1],a[j]
            a[j-1],a[j]=gcd(u,v),lcm(u,v)
    assert all(y%x==0 for x,y in zip(a,a[1:]))
    return prod(a[i+1]//a[i] for i in range(0,len(a),2)),a

def tensor(a,b):return prod(gcd(x,y) for x in a for y in b)
def energy(columns):
    z=[[tensor(a,b) for b in columns] for a in columns]
    H=prod(prod(row) for row in z)
    cut=lcm(*(prod(z[i][j] for i in range(len(z)) for j in range(len(z)) if s[i] and not s[j]) for s in product((0,1),repeat=len(z))))
    assert H%cut**4==0
    return H//cut**4

def test(columns,ps):
    J,a=compress(columns);E=energy(columns);R=prod(prod(c) for c in columns)
    assert R%J==0 and J>0 and a[-1]%J==0
    from math import isqrt
    assert isqrt(R//J)**2==R//J
    assert E%J==0 and isqrt(isqrt(E//J))**4==E//J
    for p in ps:
        profiles=[[sum(vp(x,p)>=j for x in c) for j in range(1,1+max(vp(x,p) for x in a))] for c in columns]
        b=[sum(row) for row in zip(*profiles)]
        assert vp(J,p)==sum(x%2 for x in b)
    return J,E

def actual(n):
    x=Symbol('x');L=lcm(*range(1,n+1));A=Poly(L+sum((L//k)*x**k for k in range(1,n+1)),x,domain=ZZ)
    columns=[]
    for d in divisors(n)[1:]:
        P=Poly(cyclotomic_poly(d,x),x,domain=ZZ);m=P.degree()
        cols=[];B=A%P
        for _ in range(m):
            cols.append([B.nth(i) for i in range(m)]);B=(B*Poly(x,x,domain=ZZ))%P
        M=Matrix(m,m,lambda i,j:cols[j][i]);S=smith_normal_form(M,domain=ZZ)
        c=[abs(int(S[i,i])) for i in range(m)]
        assert prod(c)==abs(int(A.resultant(P)))
        columns.append(c)
    J,E=test(columns,[2,3,5,7,11,13]);print('actual',n,'Jbits',J.bit_length(),'Ebits',E.bit_length(), 'fourth root',__import__("math").isqrt(__import__("math").isqrt(E//J)),flush=True)

def strict_control():
    n=115**2;p=11;e=3;K=5;M=p**K;x=Symbol('x')
    m=n//p**e;H=Poly(sum(pow(i,-1,p)*x**i for i in range(1,m+1)),x,modulus=p)
    # Compute the total critical gcd using modular exponentiation in the small ring.
    one=Poly(1,x,modulus=p);a=one;b=Poly(x,x,modulus=p);r=n
    while r:
        if r&1:a=(a*b)%H
        b=(b*b)%H;r//=2
    g=H.gcd(a-one); assert g.degree()==2 and g==Poly((x-3)*(x-9),x,modulus=p)
    depths=[]
    for a in (3,9):
        z=pow(a,p**(K-1),M);assert pow(z,5,M)==1 and z%p==a
        value=p**e
        for i in range(1,n+1):
            j=i;t=0
            while j%p==0:j//=p;t+=1
            value=(value+p**(e-t)*pow(j,-1,M)*pow(z,i%5,M))%M
        depths.append(vp(value,p))
    assert depths==[1,2]
    J,E=test([[p,p*p]],[p]);assert (vp(J,p),vp(E,p))==(1,5)
    print('strict actual n,p,depths,v(J),v(E):',n,p,depths,1,5,flush=True)

if __name__=='__main__':
    rng=Random(396397);ps=[2,3,5,7]
    for _ in range(500):
        columns=[[prod(p**rng.randrange(5) for p in ps) for _ in range(rng.randrange(1,6))] for _ in range(rng.randrange(1,6))]
        test(columns,ps)
    print('500 deterministic synthetic profiles PASS',flush=True)
    for n in (7,9,25):actual(n)
    strict_control()
