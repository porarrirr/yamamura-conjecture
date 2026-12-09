from itertools import product
from math import gcd, lcm
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form


def local_checks():
    checked = 0
    for t in range(1, 5):
        vectors = list(product(range(4), repeat=t))
        for a, c in product(vectors, repeat=2):
            odd_a, odd_c = [x % 2 for x in a], [x % 2 for x in c]
            matches = [sum(odd_a[i] * odd_c[(i + j) % t] for i in range(t)) for j in range(t)]
            depth = [sum(min(a[i], c[(i + j) % t]) for i in range(t)) for j in range(t)]
            assert sum(matches) == sum(odd_a) * sum(odd_c)
            assert max(matches) <= max(depth)
            assert sum(matches) <= sum(depth)
            for f in (1, 2, 3, 4):
                vj = f*f*sum(matches)
                assert vj % 2 == ((f*sum(a)) % 2)*((f*sum(c)) % 2)
            checked += 1
    for v in product(range(5), repeat=5):
        assert sum(v) % 2 <= sum(x % 2 for x in v)
    # Common odd norms but even ordinary cross content; and even/even false support.
    assert sum(min(a,b) for a in (1,2) for b in (3,2)) == 6
    assert sum(x%2 for x in (1,2))*sum(x%2 for x in (3,2)) == 1
    assert sum(min(a,b) for a in (2,0) for b in (2,0)) == 2
    assert sum(x%2 for x in (2,0))*sum(x%2 for x in (2,0)) == 0
    print('local profile pairs:', checked, '; relative fiber profiles: 3125')


def cyclic_mul(a, b):
    n = len(a)
    c = [0]*n
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    c[(i+j)%n] += x*y
    return c


def actual_check(q):
    n = q*q
    L = lcm(*range(1, n+1))
    A = [L+L//n] + [L//j for j in range(1,n)]
    B = cyclic_mul(A, [A[(-j)%n] for j in range(n)])
    a = [sum(B[j] for j in range(r,n,q)) for r in range(q)]
    w = [1]+[0]*(n-1)
    for k in range(q):
        z = [0]*n
        for j, b in enumerate(B):
            z[(j*(1+k*q))%n] = b
        w = cyclic_mul(w,z)
    for r in range(1,q):
        assert len(set(w[r::q])) == 1
    c = w[::q]
    assert all(a[j]==a[-j] and c[j]==c[-j] for j in range(1,q))
    X = sp.Symbol('X')
    m = (q-1)//2
    T = [sp.Integer(2), X]
    for j in range(2,m+1):
        T.append(sp.expand(X*T[-1]-T[-2]))
    P = 1+sum(T[1:])
    def real(v):
        return v[0]+sum(v[j]*T[j] for j in range(1,m+1))
    U = abs(int(sp.resultant(P,real(a),X)))
    V = abs(int(sp.resultant(P,real(c),X)))
    F = L+sum((L//j)*X**j for j in range(1,n+1))
    assert U == abs(int(sp.resultant(sp.cyclotomic_poly(q,X),F,X)))
    assert V == abs(int(sp.resultant(sp.cyclotomic_poly(n,X),F,X)))
    def smith(v):
        cols=[]
        for j in range(m):
            r=sp.Poly(sp.rem(real(v)*X**j,P,X),X)
            cols.append([int(r.nth(i)) for i in range(m)])
        S=smith_normal_form(sp.Matrix(cols).T,domain=sp.ZZ)
        return [abs(int(S[i,i])) for i in range(m)]
    sa,sc=smith(a),smith(c)
    from math import prod
    assert prod(sa)==U and prod(sc)==V
    assert all(gcd(u,v)==1 for u in sa for v in sc)
    assert gcd(U,V)==1
    print('q=',q,'actual norm bits:', U.bit_length(),V.bit_length(),'; gcd=1')


if __name__ == '__main__':
    local_checks()
    for q in (3,5,7):
        actual_check(q)
    print('PASS; SymPy',sp.__version__)
