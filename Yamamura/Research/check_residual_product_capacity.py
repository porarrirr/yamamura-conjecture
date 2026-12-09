import itertools
import math
import warnings
import sympy as S
from sympy.utilities.exceptions import SymPyDeprecationWarning
warnings.filterwarnings('ignore', category=SymPyDeprecationWarning)
X = S.symbols('X')

def compressed(n,j,p):
    m=n//j
    return S.Poly.from_list(([1]+[pow(j*math.comb(j*h,j),-1,p) for h in range(1,m+1)])[::-1],X,modulus=p)

def actual_fibre(n,j,p):
    m=n//j
    H=S.Poly(sum(X**h for h in range(m)),X,modulus=p)
    for r in range(1,j+1):
        coeff=[pow(j*h+r,-1,p) for h in range(m)]
        if r==j: poly=S.Poly(1+sum(c*X**(h+1) for h,c in enumerate(coeff)),X,modulus=p)
        else: poly=S.Poly(sum(c*X**h for h,c in enumerate(coeff)),X,modulus=p)
        H=S.gcd(H,poly)
    return H.monic()

def feasible_constants(P,p):
    _, fac=S.factor_list(P)
    z=[set() for _ in range(P.degree()+1)]; z[0]={1}
    for f,e in fac:
        d=f.degree(); c=int(f.TC())%p
        for _ in range(e):
            for k in range(P.degree(),d-1,-1): z[k].update(a*c%p for a in z[k-d])
    return z,[(f.degree(),int(f.TC())%p,e) for f,e in fac]

def cap(n,j,p):
    m=n//j; P=compressed(n,j,p); z,fac=feasible_constants(P,p)
    g=math.gcd(m,p-1); gprime=g//math.gcd(g,j+1)
    good=[b for b in range(m//(j+1)+1) if any(pow(c,gprime,p)==1 for c in z[(j+1)*b])]
    return max(good),good,fac

def compound_certificate(n,j,b,g):
    m=n//j; K=j*math.comb(n,j)
    P=S.Poly(K*(1+sum(X**h/S.Integer(j*math.comb(j*h,j)) for h in range(1,m+1))),X)
    D=math.lcm(*(int(c.q) for c in P.all_coeffs()))
    C=S.zeros(m)
    for i in range(m-1): C[i+1,i]=D
    for i in range(m): C[i,m-1]=-D*P.nth(i)
    k=(j+1)*b; ix=list(itertools.combinations(range(m),k)); W=S.Matrix([[C.extract(a,c).det() for c in ix] for a in ix])
    return abs(int((W**g-D**(k*g)*S.eye(len(ix))).det()))

checks=positive=0
for n in range(3,42,2):
    for j in S.divisors(n):
        if n//j<3: continue
        for p in list(S.primerange(n+1,n+60))[:4]:
            P=compressed(n,j,p); B=actual_fibre(n,j,p); c,good,_=cap(n,j,p)
            assert P.rem(B**(j+1)).is_zero
            assert B.degree()<=c
            # Any union of Frobenius orbits in the actual fibre must pass the test.
            _, fac=S.factor_list(B)
            poss={0}
            for f,_ in fac: poss|={a+f.degree() for a in list(poss)}
            assert poss.issubset(good)
            positive+=B.degree()>0;checks+=1
print('actual fibre controls',checks,'nonempty',positive)
for n,j,p in [(25,1,751),(25,1,4572551),(49,1,883),(441,7,883),(441,9,443),(81,3,89)]:
    c,good,fac=cap(n,j,p);B=actual_fibre(n,j,p)
    print('n,j,p',n,j,p,'old',n//j//(j+1),'new',c,'actual',B.degree(),'admissible',good,'factors',fac)
    assert B.degree()<=c
assert cap(25,1,751)[0] < 11
assert cap(441,7,883)[0] < 7
# Exact characteristic-zero compound determinants, independent of modular factor DP.
for n in [3,5,7]:
    for b in range(1,n//2+1):
        N=compound_certificate(n,1,b,1)
        assert N>0
        for p in S.primerange(n+1,80):
            if math.gcd(n,p-1)==1 and b in cap(n,1,p)[1]: assert N%p==0
        print('compound',n,b,'bits',N.bit_length())

# Strict image-subgroup refinement, rather than merely testing mu_g.
n,j,p=75,5,337
m=n//j; g=math.gcd(m,p-1); z,fac=feasible_constants(compressed(n,j,p),p)
old=[b for b in range(m//(j+1)+1) if any(pow(c,g,p)==1 for c in z[(j+1)*b])]
new=cap(n,j,p)[1]
assert old==[0,2] and new==[0] and actual_fibre(n,j,p).degree()==0
print('strict image subgroup',n,j,p,g,g//math.gcd(g,j+1),old,new,fac)
# Independent full actual Hensel evaluation of a known hard-degree witness.
n,p,z=25,751,80
assert pow(z,n,p)==1 and z!=1
q=p*p
z=(z-(pow(z,n,q)-1)*pow(n*pow(z,n-1,q),-1,q))%q
v=(1+sum(pow(z,k,q)*pow(k,-1,q) for k in range(1,n+1)))%q
assert pow(z,n,q)==1 and v%p==0 and v!=0
assert actual_fibre(n,1,p).degree()==1 and cap(n,1,p)[0]==1
print('hard witness',n,p,z,v,v//p)
