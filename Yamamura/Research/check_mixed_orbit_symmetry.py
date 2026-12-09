"""Exact finite field certificates. Python 3.11+, SymPy 1.14."""
from itertools import combinations
from math import gcd, isqrt, lcm
from random import Random
import sympy as S
X = S.Symbol('X')
CASES = [
 (11, 6, 80524, 38418, [([1,-1,-4,2,3,-5],80525,-1,0)]),
 (23, 9, 70811929, 75786019, [([1,3],22,1,0),([1,-11,-1],48,-1,1),([1,-11,-10,-1,-2,-3],3218171,1,3)]),
 (43, 7, 14000761, 5009653, [([1,-7],6,1,0),([1,1,17,-19,-16,-1],3500201,-1,1)]),
]
def pol(coeff,p): return S.Poly.from_list(coeff, X, modulus=p)
def xp(f,k,p):
    a=pol([1],p); b=pol([1,0],p)%f
    while k:
        if k&1: a=a*b%f
        b=b*b%f; k//=2
    return a

def chi(a,p):
    z=pow(int(a)%p,(p-1)//2,p)
    return -1 if z==p-1 else z

def U(p,m): return pol([pow(k,-1,p) for k in range(m,0,-1)],p)
def norm_g(n,p,fs):
    ans=1
    for f,o,_,_ in fs:
        g=(xp(f,n%o,p)-pol([1],p))*S.invert(pol([1,-1],p),f)%f
        ans=ans*int(f.resultant(g))%p
    return ans

def odd_singular_fraction(fs):
    from fractions import Fraction
    ds=[int(S.prod(q**((a+1)//2) for q,a in S.factorint(o).items())) for _,o,_,_ in fs if o%2]
    total=Fraction(0)
    for k in range(1,len(ds)+1):
        for sub in combinations(ds,k):total+=Fraction((-1)**(k+1),lcm(*sub))
    return total

def main():
    rng=Random(20261209); pairs=direct=0
    for p,m,u,v,raw in CASES:
        assert S.isprime(p) and 1<m<p
        fs=[(pol(c,p),o,sg,j) for c,o,sg,j in raw]
        L=lcm(*(o for _,o,_,_ in fs)); assert gcd(v,L)==1 and v*v%L==u
        prod=pol([1],p); sign=1
        for f,o,sg,j in fs:
            assert f.is_irreducible and f.eval(1)%p!=0 and xp(f,o,p).is_one
            assert all(not xp(f,o//q,p).is_one for q in S.factorint(o))
            assert u%o==sg*pow(p,j,o)%o
            prod*=f
            if sg==-1:sign*=chi(f.TC(),p)
        assert prod==U(p,m).monic() and sign==-1
        samples=[0,1,2,3,5,L-1]+[o for _,o,_,_ in fs]+[rng.randrange(L) for _ in range(128)]
        for s in samples:
            if s%2==0: s+=L if L%2 else 1
            n=s*s
            A=norm_g(n,p,fs); B=norm_g(n*u,p,fs)
            assert chi(A,p)==-chi(B,p), (p,m,s,A,B)
            assert (A==0)==any(n%o==0 for _,o,_,_ in fs)
            pairs+=1
        for n in range(m*p+(1-m*p)%4,(m+1)*p,4):
            g=pol([1]*n,p)
            a=pol([pow(k//p,-1,p) if k and k%p==0 else 0 for k in range(m*p,-1,-1)],p)
            R=int(g.resultant(a))%p
            assert R==pow(pow(m,-1,p),n-1,p)*norm_g(n,p,fs)%p
            direct+=1
        print('p,m,L,odd-root singular fraction:',p,m,L,odd_singular_fraction(fs))
        examples=[]
        for e in range(1,12):
            lo=m*p**e; hi=(m+1)*p**e
            s=isqrt(lo-1)+1; s+=1-s%2
            for s in range(s,min(s+1000,isqrt(hi-1)+1),2):
                n=s*s; q=1<<(n.bit_length()-1)
                if 3*q<=2*n<7*q//2 and chi(norm_g(n,p,fs),p)==-1:
                    examples.append((e,s,n));break
            if len(examples)>=3:break
        print('hard-quarter examples:',examples)
        assert examples
    from sympy.ntheory.modular import solve_congruence
    periods=[lcm(*(o for _,o,_,_ in raw)) for _,_,_,_,raw in CASES]
    M=lcm(2,*periods)
    allfs=[[(pol(c,p),o,sg,j) for c,o,sg,j in raw] for p,m,u,v,raw in CASES]
    flips=[]
    for i,(_,_,_,v,_) in enumerate(CASES):
        w,mod=solve_congruence((1,2),*((v if i==j else 1,L) for j,L in enumerate(periods)))
        assert mod==M and gcd(int(w),M)==1
        flips.append(int(w))
    def pattern(s):return tuple(chi(norm_g(s*s,p,fs),p) for (p,_,_,_,_),fs in zip(CASES,allfs))
    for s in [1,16105,3218171,3500201,16105*3500201]+[2*rng.randrange(M)+1 for _ in range(32)]:
        a=pattern(s)
        for i,w in enumerate(flips):
            assert pattern(s*w)==tuple(-z if i==j else z for j,z in enumerate(a))
    q=2**1147
    lo=max(6*11**331,9*23**253,7*43**211,3*q//2)
    hi=min(7*11**331,10*23**253,8*43**211,7*q//4)
    assert hi>lo and isqrt(hi-1)-isqrt(lo-1)>2*M
    print('common period',M,'independent flips',flips,'joint checks',37*3)
    print('PASS:',pairs,'paired checks;',direct,'full degree resultants')
if __name__=='__main__':main()
