"""Exact finite checks of reciprocal full-fiber multiplicity (not a proof)."""
from math import prod
import sympy as sp
X = sp.Symbol('X')

def poly(coeffs, p):
    return sp.Poly.from_list(list(reversed(coeffs)), X, modulus=p)

def check(n, L, p):
    M = n // L
    c = pow(prod(s-L for s in range(1,L)) % p, -1, p)
    a = [c] + [pow(prod(L*h+r for r in range(1,L+1)) % p, -1, p) for h in range(M)]
    C = poly(a,p)
    G = poly([1]*M,p)
    blocks = [poly([int(r==L)]+[pow(L*h+r,-1,p) for h in range(M)],p) for r in range(1,L+1)]
    U = G
    for B in blocks:
        U = sp.gcd(U,B)
    Cstar = poly([0]+a[::-1],p)
    H = C+Cstar # n and L odd
    R = sp.gcd(U,poly([int(U.nth(i)) for i in range(U.degree(),-1,-1)],p))
    assert H.degree()==M+1
    for P,k in ((C,L+1),(Cstar,L+1),(H,L+2)):
        Q=P
        for j in range(k):
            assert Q.rem(R).is_zero
            Q=Q.diff()
        assert sp.gcd(Q,R).degree()==0
    assert R.degree()*(L+2)<=M+1
    if L==1:
        F=C
        assert H.diff()==(n+1)*poly(a[::-1],p)
        V=sp.gcd(F,poly(a[::-1],p))
        assert sp.gcd(V,G)==R
        assert sp.gcd(H,H.diff())==V.monic()
    return R.degree()

def main():
    total=hits=large_hits=0
    for n in range(3,82,2):
        for p in list(sp.primerange(n+1,n+40))[:4]:
            for L in sp.divisors(n):
                if L>=n: continue
                r=check(n,int(L),int(p)); total+=1; hits+=r>0; large_hits+=(L>1 and r>0)
    for n,p in [(15,4019),(21,41)]:
        assert check(n,1,p)==2
        total+=1; hits+=1
    n,p=77,101
    f=int(sp.n_order(p,n)); assert f==30 and pow(p,f//2,n)==n-1
    assert 2*f<=n and 3*f>n+1
    assert all(f!=L*int(sp.n_order(p,n//L)) for L in sp.divisors(n) if 1<L<n)
    F=poly([1]+[pow(k,-1,p) for k in range(1,n+1)],p)
    assert sp.gcd(F,sp.Poly(sp.cyclotomic_poly(n,X),X,modulus=p)).degree()==0
    print(f'{total} exact reciprocal block checks; {hits} nonempty reciprocal fiber cases, {large_hits} with L>1; strict example n={n}, p={p}, f={f}; SymPy {sp.__version__}')
if __name__=='__main__':main()
