"""Finite checks of the differential fiber lemma; not a proof by enumeration."""
from math import prod
import sympy as sp

X = sp.Symbol('X')

def poly(a, p):
    return sp.Poly.from_list(list(reversed(a)), X, modulus=p)

def theta(a, L, r, p):
    # Arrays represent Y*B; the Laurent B has exponents i-1.
    return [(L*(i-1)+r)*v % p for i,v in enumerate(a)]

def check(n, p, L):
    M = n//L
    c = pow(prod(s-L for s in range(1,L)) % p, -1, p)
    C = [c] + [pow(prod(L*h+r for r in range(1,L+1)) % p,-1,p) for h in range(M)]
    # Recover Y*B_r by applying the complementary differential operator.
    blocks=[]
    for r in range(1,L+1):
        D=C[:]
        for s in range(1,L+1):
            if s!=r: D=theta(D,L,s,p)
        expected=[int(r==L)]+[pow(L*h+r,-1,p) for h in range(M)]
        assert D==expected
        blocks.append(poly(expected,p))
    D=C[:]
    for s in range(1,L+1): D=theta(D,L,s,p)
    assert D==[0]+[1]*M
    G=poly([1]*M,p)
    g=G
    for b in blocks: g=sp.gcd(g,b)
    P=poly(C,p)
    # Compare full-fiber gcd to roots of multiplicity >= L+1 in C.
    h=G
    derivative=P
    for j in range(L+1):
        h=sp.gcd(h,derivative)
        derivative=derivative.diff()
    assert g==h
    assert sp.gcd(g,derivative).degree()==0
    assert (L+1)*g.degree()<=M
    # Independent substitution: full fibers iff g(X^L) divides F_n.
    F=poly([1]+[pow(k,-1,p) for k in range(1,n+1)],p)
    a=[0]*(L*g.degree()+1)
    for j in range(g.degree()+1): a[L*j]=int(g.nth(j))
    assert F.rem(poly(a,p)).is_zero
    # Test the nonempty fiber count.
    return int(g.degree())

def main():
    count=hits=0
    for n in range(3,81):
        for p in list(sp.primerange(n+1,n+40))[:4]:
            for L in sp.divisors(n):
                if L>=n: continue
                k=check(n,int(p),int(L));count+=1;hits+=bool(k)
    # Stronger than #69 even after checking all possible L, and stronger
    # than the ordinary 2*ord <= n double-root degree bound.
    n,p,d,L=1089,1097,1089,11
    b=int(sp.n_order(p,d//L)); f=int(sp.n_order(p,d))
    eligible=[int(l) for l in sp.divisors(d) if 1<l<d and f==l*sp.n_order(p,d//l)]
    assert eligible==[11] and L*L<n and 2*f<=n and (L+1)*b>n//L
    F=poly([1]+[pow(k,-1,p) for k in range(1,n+1)],p)
    phi=sp.Poly(sp.cyclotomic_poly(d,X),X,modulus=p)
    assert sp.gcd(F,phi).degree()==0
    print(f'{count} block/operator/gcd checks, {hits} nonempty full-fiber cases; strict example n={n}, p={p}, L={L}, b={b}, f={f}')
    print('SymPy',sp.__version__)

if __name__=='__main__': main()
