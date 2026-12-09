from itertools import product
from math import isqrt, gcd
import sympy as sp

X = sp.Symbol('X')


def icbrt(x):
    return int(sp.integer_nthroot(x, 3)[0])


def params(n, t):
    A = min(t, icbrt(n*t//2))
    C = t//A
    D = 2*A
    B = (4*A-1)//C+1
    return A, B, C, D


def bound(n, t, A, B, C, D):
    assert A*C <= t and A*B*C > A*D+D*(D-1)//2
    return (A-1+t*(B-1)+n*(C-1))//D


def harmonic(n, p):
    return sp.Poly.from_list([pow(i, -1, p) for i in range(n, 0, -1)]+[1], X, modulus=p)


def rref(matrix, p):
    a = [list(row) for row in matrix]
    rows, cols, piv = len(a), len(a[0]), []
    for j in range(cols):
        i = next((i for i in range(len(piv), rows) if a[i][j] % p), None)
        if i is None:
            continue
        k = len(piv)
        a[k], a[i] = a[i], a[k]
        u = pow(a[k][j] % p, -1, p)
        a[k] = [u*v % p for v in a[k]]
        for i in range(rows):
            if i != k and a[i][j]:
                u = a[i][j]
                a[i] = [(v-u*w) % p for v, w in zip(a[i], a[k])]
        piv.append(j)
        if len(piv) == rows:
            break
    return a, piv


def jet_checks():
    checks = 0
    for n, t, p in [(15,5,17),(21,7,23),(35,7,37),(45,15,47),(49,7,53),(81,27,83)]:
        mod = sp.Poly(X**t, X, modulus=p)
        f = harmonic(n, p).rem(mod)
        for A in range(1, min(t,6)+1):
            for C in range(1, min(t//A,6)+1):
                cols = []
                for a, c in product(range(A), range(C)):
                    g = (sp.Poly(X**a, X, modulus=p)*f**c).rem(mod)
                    cols.append([int(g.nth(j)) % p for j in range(t)])
                assert len(rref(list(zip(*cols)),p)[1]) == A*C
                checks += 1
    return checks


def deriv(g, n, t, p):
    h = {}
    def add(a,b,c,v):
        h[(a,b,c)] = (h.get((a,b,c),0)+v) % p
    for (a,b,c), v in g.items():
        if a:
            add(a,b,c,a*v)
            add(a+1,b,c,-a*v)
        if b:
            add(a,b,c,t*b*v)
            add(a+1,b,c,-t*b*v)
        if c:
            add(a+1,b,c-1,c*v)
            add(a+1,b+n//t,c-1,-c*v)
    return {key:v for key,v in h.items() if v}


def auxiliary_check(n,t,p,A,B,C,D):
    K = bound(n,t,A,B,C,D)
    assert D <= p and n % t == 0
    mons = list(product(range(A),range(B),range(C)))
    cols = []
    for mon in mons:
        g, col = {mon:1}, []
        for j in range(D):
            row = [0]*(A+j)
            for (a,b,c), v in g.items():
                if c == 0:
                    row[a] = (row[a]+v) % p
            col += row
            g = deriv(g,n,t,p)
        cols.append(col)
    mat,piv = rref(list(zip(*cols)),p)
    free = next(i for i in range(len(mons)) if i not in piv)
    v = [0]*len(mons)
    v[free] = 1
    for i,j in enumerate(piv):
        v[j] = -mat[i][free] % p
    f = harmonic(n,p)
    psi = sp.Poly(0,X,modulus=p)
    for (a,b,c),coef in zip(mons,v):
        if coef:
            psi += coef*sp.Poly(X**(a+t*b),X,modulus=p)*f**c
    assert not psi.is_zero and psi.degree() <= A-1+t*(B-1)+n*(C-1)
    G = sp.Poly(sum(X**j for j in range(t)),X,modulus=p)
    g = f.gcd(G)
    assert psi.rem(g**D).is_zero and g.degree() <= K
    return g.degree()


def separation(q,r,p,f,B0,J):
    n,t = (q*r)**2,q*q*r
    k = n.bit_length()-1
    assert 6*2**k <= 4*n < 7*2**k and p > n
    assert all(p%i for i in range(2,isqrt(p)+1))
    assert pow(p,f,t)==1 and all(pow(p,f//int(l),t)!=1 for l in sp.factorint(f))
    assert pow(p,B0,q*r)==1 and all(pow(p,B0//int(l),q*r)!=1 for l in sp.factorint(B0))
    assert t//gcd(t,pow(p,B0,t)-1)==J
    z = icbrt(2*n)
    a = z*z//2
    old = (a-1+n*(3*z-2))//(2*a)
    pars = params(n,t)
    new = bound(n,t,*pars)
    assert new < f <= old and (J+1)*f <= n
    print('strict separation',n,t,p,f,pars,new,old,(J+1)*f)


def main():
    count=positive=0
    examples=[]
    for n in [9,15,21,25,27,35,45,49,63,81,99,105,121,135,169,225]:
        ts=[int(t) for t in sp.divisors(n) if t>1]
        for p in list(sp.primerange(n+1,3*n+1))[:30]:
            f=harmonic(n,int(p))
            for t in ts:
                A,B,C,D=params(n,t)
                assert D<=p
                g=f.gcd(sp.Poly(sum(X**j for j in range(t)),X,modulus=p))
                assert g.degree()<=bound(n,t,A,B,C,D)
                count+=1
                if g.degree()>0:
                    positive+=1
                    if t<n and len(examples)<5:
                        examples.append((n,t,int(p)))
    print('actual gcd controls',count,'positive',positive,'proper-divisor examples',examples)
    print('jet rank controls',jet_checks())
    for n,t,p in examples+[(15,5,17),(21,7,23)]:
        assert auxiliary_check(n,t,p,*((1,6,2,4) if t==3 else (2,4,2,4)))>=0
    print('auxiliary controls',len(examples)+2)
    separation(101,103,7097784409,128775,1275,101)
    separation(263,307,76825731649,1757103,6681,263)


if __name__=='__main__':
    main()
