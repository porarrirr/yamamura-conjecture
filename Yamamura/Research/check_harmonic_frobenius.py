"""Exact certificates for harmonic-norm Frobenius support.
Run: python3 Yamamura/Research/check_harmonic_frobenius.py
Requires SymPy (integer polynomial resultant only).
"""
from functools import cache
from math import gcd, isqrt, lcm, prod
from sympy import Poly, Symbol, ZZ

X = Symbol('x')
M = [m for m in range(3, 102, 2) if all(m%d for d in range(2,isqrt(m)+1))]
FACTORS = {3:[11],5:[137],7:[3,3,11,11],11:[97,863],13:[29,43,919],
 17:[37,1138979],19:[3,37,7440427],23:[3,3,5,761,583859],29:[43,43,4990290163],
 31:[109,2667653736673],37:[11,188279071,10839223],41:[11,85691034670497533],
 43:[7,11,140473,570553,6639593]}
CERT = {1138979:(2,{2:1,211:1,2699:1}),7440427:(5,{2:1,3:2,7:1,59051:1}),
 4990290163:(2,{2:1,3:1,11:1,13:1,31:1,373:1,503:1}),
 2667653736673:(5,{2:5,3:1,104729:1,265333:1}),
 188279071:(3,{2:1,3:1,5:1,7:2,263:1,487:1}),10839223:(3,{2:1,3:2,602179:1}),
 85691034670497533:(2,{2:2,769:1,27857943651007:1}),
 27857943651007:(5,{2:1,3:3,7:1,79:1,932889413:1}),
 932889413:(2,{2:2,7:1,13:1,373:1,6871:1}),6639593:(3,{2:3,829949:1})}

@cache
def prime(n):
    if n<10**6:
        return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
    a,f=CERT[n]
    assert prod(p**e for p,e in f.items())==n-1 and all(prime(p) for p in f)
    assert pow(a,n-1,n)==1 and all(gcd(pow(a,(n-1)//p,n)-1,n)==1 for p in f)
    return True

def polynomial(m,L,r):
    return Poly(sum((L//k)*X**(k*r%m) for k in range(1,m+1)),X,domain=ZZ)

def prime_divisors(n):
    return [p for p in range(2,n+1) if n%p==0 and prime(p)]

def bareiss(A):
    A=[row[:] for row in A]; d=1; sign=1
    for k in range(len(A)-1):
        i=next((i for i in range(k,len(A)) if A[i][k]),None)
        if i is None:return 0
        if i!=k:A[i],A[k]=A[k],A[i];sign=-sign
        pivot=A[k][k]
        for i in range(k+1,len(A)):
            for j in range(k+1,len(A)):
                A[i][j],r=divmod(pivot*A[i][j]-A[i][k]*A[k][j],d)
                assert r==0
            A[i][k]=0
        d=pivot
    return sign*A[-1][-1]

def norm_check(m,h):
    # Quotient by G_m: X^(m-1) = -(1+...+X^(m-2)).
    c=[int(h.nth(i)) for i in range(m)]
    return bareiss([[c[(i-j)%m]-c[(m-1-j)%m] for j in range(m-1)] for i in range(m-1)])

def main():
    tests=0; collisions=[]; identity=[]
    for m in M:
        L=lcm(*range(1,m+1)); G=Poly(sum(X**i for i in range(m)),X,domain=ZZ)
        H=polynomial(m,L,1); R=abs(int(G.resultant(H))); Y=int(H.eval(1))
        assert R>0 and gcd(R,Y)==1
        if m<=43:assert abs(norm_check(m,H))==R
        for ell in prime_divisors(m-1):
            # any generator of the unique subgroup of prime order ell suffices
            r=next(r for r in range(2,m) if pow(r,ell,m)==1)
            J=polynomial(m,L,r)
            g=gcd(R,int(G.resultant(H+J)),int(G.resultant(H+2*J)))
            if g!=1:
                u=g
                for q in range(m+1,1001,m):
                    if u%q==0:
                        assert prime(q)
                        while u%q==0:u//=q
                assert u==1,(m,ell,r,g)
                collisions.append((m,ell,r,g))
            tests+=1
        if m in (17,19,23,31):
            for r in range(2,m):
                J=polynomial(m,L,r)
                assert gcd(R,int(G.resultant(H+J)),int(G.resultant(H+2*J)))==1
        if m in FACTORS:
            F=FACTORS[m]; assert prod(F)==Y and all(prime(p) for p in F)
            for q in sorted(set(F)):
                if q<=m or q%m==1 or m*q%4!=1:continue
                assert (Y+q*L)%q==0 and (Y+q*L)%(q*q)!=0
                if F.count(q)>1:assert (m,q)==(7,11)
                identity.append((m,q,F.count(q)))
    # Actual collision positive control, not merely a resultant gcd.
    m,q=29,59; L=lcm(*range(1,m+1)); H=polynomial(m,L,1)
    roots=[z for z in range(2,q) if pow(z,m,q)==1 and int(H.eval(z))%q==0]
    assert len(roots)>=2
    print('multipliers',len(M),'prime-subgroup gcd checks',tests,'nontrivial',collisions)
    print('identity exceptions (m,q,v_q(Y))',identity)
    print('m=29, q=59 collision roots',roots)
    print('PASS')

if __name__=='__main__':main()
