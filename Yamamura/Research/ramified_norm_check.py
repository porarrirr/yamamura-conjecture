"""Exact replay of research/strategies/ramified-norm-squareclass.md."""
from math import lcm
import sympy as s
from sympy.polys.factortools import dup_zz_hensel_lift
from sympy.polys.domains import ZZ

x = s.Symbol('x')


def vp(a, p, cap):
    if not a:
        return cap
    i = 0
    while i < cap and a % p == 0:
        a //= p
        i += 1
    return i


def rem(a, g, mod):
    # ascending coefficient lists; g monic
    a = [int(c) % mod for c in a]
    d = len(g)-1
    for i in range(len(a)-1, d-1, -1):
        c = a[i]
        if c:
            for k in range(d):
                a[i-d+k] = (a[i-d+k]-c*g[k]) % mod
    return (a[:d] + [0]*d)[:d]


def advance(a, g, mod):
    # multiply by 1+T modulo g
    d = len(a)
    c = a[-1]
    return [(a[i]+(a[i-1] if i else 0)-c*g[i]) % mod for i in range(d)]


def predict(n, p, K=6):
    assert n % 2 and n % p == 0 and p > 2 and s.isprime(p)
    b = vp(n,p,1000)
    m = n//p**b
    mod = p**K
    L = lcm(*range(1,n+1))
    A = [L]+[L//k for k in range(1,n+1)]
    f = s.Poly(x**m-1,x)
    fs = s.factor_list(f,modulus=p)[1]
    assert all(e==1 for _,e in fs)
    gs = [g.monic() for g,_ in fs]
    lifts = dup_zz_hensel_lift(p,[int(c) for c in f.all_coeffs()],
             [[int(c) for c in g.all_coeffs()] for g in gs],K,ZZ)
    lifts = [list(map(int,reversed(g))) for g in lifts]
    V = 0
    unit = 1
    details = []
    # j=0: unramified roots other than 1
    for g in lifts:
        d = len(g)-1
        if d==1 and g[0]%p==p-1:
            continue
        a = rem(A,g,mod)
        v = min(vp(c,p,K) for c in a)
        if v==K:
            raise ValueError('increase K (unramified)')
        gb = s.Poly.from_list(list(reversed([c%p for c in g])),x,modulus=p)
        ab = s.Poly.from_list(list(reversed([(c//p**v)%p for c in a])),x,modulus=p)
        u = int(gb.resultant(ab))%p
        assert u
        V += d*v
        unit = unit*u%p
        details.append((0,d,v,0))
    # j>=1: all m-th roots times primitive p^j-th roots
    for j in range(1,b+1):
        e = p**(j-1)*(p-1)
        phi = s.Poly(sum((1+x)**(k*p**(j-1)) for k in range(p)),x)
        h = list(map(int,reversed(phi.all_coeffs())))
        rows = [[0]*m for _ in range(e)]
        a = [1]+[0]*(e-1)
        for k,ak in enumerate(A):
            for i,c in enumerate(a):
                rows[i][k%m] = (rows[i][k%m]+ak*c)%mod
            a = advance(a,h,mod)
        for g in lifts:
            d = len(g)-1
            vals = [min(vp(c,p,K) for c in rem(row,g,mod)) for row in rows]
            v,i = min((v,i) for i,v in enumerate(vals))
            if v==K:
                raise ValueError('increase K (ramified)')
            V += d*(e*v+i)
            details.append((j,d,v,i))
    return V, int(s.legendre_symbol(unit,p)), details


def exact(n):
    L = lcm(*range(1,n+1))
    A = s.Poly.from_list([L//k for k in range(n,0,-1)]+[L],x)
    G = s.Poly.from_list([1]*n,x)
    return int(G.resultant(A))


def moddet(n,p,K):
    # Independent quotient determinant in Z/p^K; no cyclotomic decomposition.
    M = p**K
    L = lcm(*range(1,n+1))
    a = [(L+L//n)%M]+[(L//k)%M for k in range(1,n)]
    mat = [[(a[(i-j)%n]-a[(n-1-j)%n])%M for j in range(n-1)] for i in range(n-1)]
    D = 1
    for j in range(n-1):
        k = min(range(j,n-1),key=lambda k:vp(mat[k][j],p,K))
        v = vp(mat[k][j],p,K)
        if v==K:
            return 0
        if k!=j:
            mat[j],mat[k] = mat[k],mat[j]
            D = -D
        row = mat[j]
        pivot = row[j]
        D = D*pivot%M
        if not D:
            return 0
        d = p**v
        inv = pow(pivot//d,-1,M//d)
        for r in mat[j+1:]:
            c = (r[j]//d*inv)%(M//d)
            if c:
                r[j+1:] = [(a-c*b)%M for a,b in zip(r[j+1:],row[j+1:])]
            r[j] = 0
    return D%M


def compare_exact(n,p,R):
    V,U,details = predict(n,p)
    v = vp(R,p,100000)
    assert V==v,(n,p,V,v,details)
    assert U==int(s.legendre_symbol((R//p**v)%p,p)),(n,p,U,details)
    return V,U


def main():
    import argparse
    import warnings
    warnings.filterwarnings('ignore',category=s.utilities.exceptions.SymPyDeprecationWarning)
    ap = argparse.ArgumentParser()
    ap.add_argument('--max-n',type=int,default=101)
    args = ap.parse_args()
    count = 0
    witnesses = []
    for n in range(5,args.max_n+1,4):
        R = exact(n)
        for p in s.factorint(n):
            V,U = compare_exact(n,p,R)
            vn = vp(n,p,1000)
            un = int(s.legendre_symbol(n//p**vn,p))
            if ((vn+V)%2 or U*un==-1) and V and n//p**vn>=p:
                witnesses.append((n,p,V,U))
            count += 1
    print('exact comparisons:',count)
    print('singular witnesses outside large-prime range:',witnesses)
    assert compare_exact(189,3,exact(189)) == (52,1)
    print('extra exact comparison (189,3):', (52,1))
    for n,p in [(21,3),(69,3),(225,3),(225,5),(441,3),(441,7)]:
        v,u,_ = predict(n,p)
        d = moddet(n,p,v+1)
        assert vp(d,p,v+1)==v and int(s.legendre_symbol(d//p**v,p))==u
        print('independent modular determinant:',n,p,v,u)


if __name__=='__main__':
    main()
