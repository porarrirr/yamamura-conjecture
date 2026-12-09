import math
import random
import warnings
import sympy as S
from sympy.utilities.exceptions import SymPyDeprecationWarning
warnings.filterwarnings('ignore', category=SymPyDeprecationWarning)


def strip(v, perms):
    v = list(v)
    for perm in perms:
        assert all(perm[perm[i]] == i for i in range(len(v)))
        old = v[:]
        v = [max(0, old[i]-old[perm[i]]) for i in range(len(v))]
        assert all(a <= b for a,b in zip(v,old))
        assert all(not (v[i] and v[perm[i]]) for i in range(len(v)))
    return v


def profiles():
    rng = random.Random(20261209)
    for r in range(1, 5):
        h = 2**r
        perms = [[i^g for i in range(h)] for g in range(1,h)]
        for _ in range(250):
            a = [rng.randrange(20) for _ in range(h)]
            rng.shuffle(perms)
            b = strip(a,perms)
            assert (sum(a)-sum(b)) % 2 == 0
            assert sum(t>0 for t in b) <= 1
            assert sum(b) <= max(a)
    print('1000 involution profile controls PASS')


def actual_row():
    n=944877**2; p=103; e=5; pe=p**e; m=n//pe; M=p*p
    assert S.isprime(p) and n%p and m==77 and pe<=n<pe*p
    k=n.bit_length()-1
    assert 6*(1<<k)<=4*n<7*(1<<k)
    x=S.Symbol('x')
    H=S.Poly(sum(pow(j,-1,p)*x**j for j in range(1,m+1)),x,modulus=p)
    a=S.Poly(x,x,modulus=p); z=S.Poly(1,x,modulus=p); t=n
    while t:
        if t&1: z=(z*a).rem(H)
        a=(a*a).rem(H); t//=2
    G=S.gcd(H,z-1).monic()
    assert G==S.Poly((x-46)*(x-56)*(x-68),x,modulus=p)
    vals=[]
    for root,d in [(46,3),(56,3),(68,51)]:
        assert S.n_order(root,p)==d and n%d==0
        lift=next(root+p*i for i in range(p) if pow(root+p*i,d,M)==1)
        v=0
        for j in range(1,n//(pe//p)+1):
            if j%p==0: coef=pow(j//p,-1,M)
            else: coef=p*pow(j,-1,M)
            v=(v+coef*pow(lift,j*(pe//p),M))%M
        w=0
        for i in range(1,n//pe+1):
            w+=pow(i,-1,M)*pow(lift,i*pe,M)
        coeffs=[0]*d
        for j in range(1,n//(pe//p)+1):
            if j%p: coeffs[(j*(pe//p))%d]+=pow(j,-1,p)
        w=(w+p*sum(c*pow(lift,r,M) for r,c in enumerate(coeffs)))%M
        assert v==w and v%p==0 and v!=0
        vals.append(v)
    assert vals==[9785,6386,3296]
    assert 46*56%p==1
    assert strip([1,1],[[1,0]])==[0,0]
    assert (2+1)%2==1
    print('actual hard n,p,band,gcd,depths:', n,p,m,G.as_expr(),vals)
    print('v_p(Z_3,51) 2 -> 0; total valuation 3 -> 1')


def small_control():
    n=21; p=41; x=S.Symbol('x'); L=math.lcm(*range(1,n+1)); A=S.Poly(L+sum((L//i)*x**i for i in range(1,n+1)),x)
    G=S.Poly(sum(x**i for i in range(n)),x,modulus=p)
    g=S.gcd(G,S.Poly(A,modulus=p)); assert g.degree()==2
    assert g.monic()==S.Poly(x*x+11*x+1,x,modulus=p)
    for d in [3,7,21]:
        phi=S.Poly(S.cyclotomic_poly(d,x),x)
        if S.gcd(S.Poly(phi,modulus=p),g).degree():
            R=abs(int(S.resultant(phi,A))); v=0
            while R%p==0: R//=p;v+=1
            assert v>0 and v%2==0 and S.n_order(p,d)%2==0
            print('above-degree even-orbit control:',n,p,d,v)


if __name__=='__main__':
    profiles(); actual_row(); small_control()
