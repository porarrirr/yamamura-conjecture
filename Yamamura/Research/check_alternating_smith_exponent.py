from itertools import product
from math import gcd, lcm, prod, isqrt
from sympy import Matrix, Poly, Symbol, cyclotomic_poly
from sympy.matrices.normalforms import smith_normal_form
from sympy.polys.domains import ZZ
from sympy.polys.galoistools import gf_gcd, gf_pow_mod, gf_sub

x=Symbol('x')
def matrix(n,d):
    L=lcm(*range(1,n+1))
    A=Poly(L+sum((L//k)*x**k for k in range(1,n+1)),x)
    phi=Poly(cyclotomic_poly(d,x),x)
    t=phi.degree()
    cols=[]
    for j in range(t):
        B=(A*Poly(x**j,x)).rem(phi)
        cols.append([B.nth(i) for i in range(t)])
    return Matrix(cols).T

def inv(M):
    D=smith_normal_form(M,domain=ZZ)
    return [abs(int(D[i,i])) for i in range(M.rows)]

def square(n): return isqrt(n)**2==n

def test(n,ds):
    mats=[matrix(n,d) for d in ds]
    a=[inv(M) for M in mats]
    t=inv(Matrix.diag(*mats))
    assert all(y%x==0 for x,y in zip(t,t[1:]))
    P=prod(t)
    assert P==prod(abs(int(M.det())) for M in mats)
    K=prod(t[::-1][::2])//prod(t[::-1][1::2])
    assert P%K==0 and square(P//K) and t[-1]%K==0
    Z=[[prod(gcd(v,w) for v in u for w in z) for z in a] for u in a]
    H=prod(prod(row) for row in Z)
    cuts=[prod(Z[i][j] for i in range(len(a)) for j in range(len(a)) if s[i] and not s[j]) for s in product([0,1],repeat=len(a))]
    E=H//lcm(*cuts)**4
    assert E%K==0 and square(E//K) and square(isqrt(E//K))
    print('actual',n,ds,'bits(P,E,K,exp)',[z.bit_length() for z in (P,E,K,t[-1])], 'strict',E>K)

for n,ds in [(9,[3,9]),(25,[5]),(49,[7]),(15,[3,5,15])]:test(n,ds)
# Actual strict hard-quarter local row. Leading reduction and independent full sums.
n,p,e,m=13225,11,3,9
assert 6*8192<=4*n<7*8192 and p**e*m<=n<p**e*(m+1)
H=[pow(j,-1,p) for j in range(m,0,-1)]
g=gf_gcd(H,gf_sub(gf_pow_mod([1,0],n,H,p,ZZ),[1],p,ZZ),p,ZZ)
assert g==[1,10,5],g
M=p**3
vv=[]
for a in (3,9):
    z=next(t for t in range(a,M,p) if pow(t,5,M)==1)
    v=p**e
    for k in range(1,n+1):
        t=k;f=0
        while t%p==0:t//=p;f+=1
        v=(v+pow(p,e-f,M)*pow(t,-1,M)*pow(z,k,M))%M
    depth=next(j for j in range(3) if v%p**(j+1))
    vv.append(depth)
    print('root',a,'lift',z,'residue',v,'depth',depth)
assert vv==[1,2]
assert sum(j*j for j in (2,1))==5 and sum(j%2 for j in (2,1))==1
print('PASS: actual matrices, hard local layer compression')
