"""Exact constant obstruction, plus direct finite-field controls (not proof by census)."""
from math import gcd, factorial, prod
import sympy as sp


def bareiss(a):
    a = [list(map(int, row)) for row in a]
    n = len(a)
    prev, sign = 1, 1
    for k in range(n-1):
        if a[k][k] == 0:
            pivot = next((i for i in range(k+1,n) if a[i][k]), None)
            if pivot is None:
                return 0
            a[k], a[pivot] = a[pivot], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                a[i][j], rem = divmod(pivot*a[i][j]-a[i][k]*a[k][j], prev)
                assert rem == 0
            a[i][k] = 0
        prev = pivot
    return sign*a[-1][-1]


def sylvester_resultant(a,b):
    m,n = a.degree(), b.degree()
    aa,bb = list(map(int,a.all_coeffs())),list(map(int,b.all_coeffs()))
    rows = [[0]*i+aa+[0]*(n-1-i) for i in range(n)]
    rows += [[0]*i+bb+[0]*(m-1-i) for i in range(m)]
    return bareiss(rows)


def certificate():
    N,t = sp.symbols('N t')
    R = (N*N-1)/4
    c = [sp.Integer(1)] + [sp.expand((-1)**j*(1+j*t)*prod(R-i*(i+1) for i in range(j))/factorial(j)**2) for j in range(1,7)]
    f = [sp.Integer(1)] + [N/(N-j) for j in range(1,7)]
    h = [f[j]-(2*f[j-1] if j>=1 else 0)+(f[j-2] if j>=2 else 0) for j in range(7)]
    cc = [sp.expand(sum(c[i]*c[j-i] for i in range(j+1))) for j in range(7)]
    scales = {2:32*(N-2)*(N-1), 3:576*(N-3)*(N-2)*(N-1),
              4:73728*(N-4)*(N-3)*(N-2),
              5:3686400*(N-5)*(N-4)*(N-3)*(N-2),
              6:176947200*(N-6)*(N-5)*(N-4)*(N-3)*(N-2)}
    rows = {}
    for j in range(2,7):
        e = sp.Poly(sp.cancel(scales[j]*sum(cc[i]*h[j-i] for i in range(j+1))),t)
        rows[j] = [sp.Poly(e.nth(k),N,domain=sp.ZZ).as_expr() for k in (2,1,0)]
    ids = [(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6)]
    ds = []
    for I in ids:
        d = sp.Poly(sp.det(sp.Matrix([rows[j] for j in I])),N,domain=sp.ZZ)
        d = d.exquo(sp.Poly((N*N-1)**3,N,domain=sp.ZZ))
        content, d = d.primitive()
        while content%2==0: content//=2
        while content%3==0: content//=3
        assert abs(content)==1
        ds.append(d)
    g=0
    for d in ds[1:]:
        result = sylvester_resultant(ds[0],d)
        assert result == int(sp.resultant(ds[0],d))
        g=gcd(g,abs(result))
    assert g==2**378*3**80, g
    print('PASS exact resultant gcd = 2^378 * 3^80 (four independent Bareiss Sylvester determinants)')


def direct():
    X=sp.symbols('X'); count=0; positive=0
    for n in range(7,102,2):
        Gs=[1]*n
        for p in list(sp.primerange(n+1,3*n+30))[:8]:
            G=sp.Poly.from_list(Gs,X,modulus=p)
            for c in (0,1,-1):
                F=sp.Poly.from_list([pow(j,-1,p) for j in range(n,0,-1)]+[c],X,modulus=p)
                k=sp.gcd(F,G).degree()
                assert k<=(n-3)//2
                count+=1; positive+=k>0
    for n,p,a,old in [(25,1901,798,16),(49,197,19,24)]:
        F=sp.Poly.from_list([pow(j,-1,p) for j in range(n,0,-1)]+[1],X,modulus=p)
        G=sp.Poly.from_list([1]*n,X,modulus=p)
        assert sp.isprime(p) and p>n and (p-1)%n==0
        assert int(F.eval(a))%p==0 and pow(a,n,p)==pow(-n,n,p)
        assert sp.gcd(F,G).degree()==0
        t=1
        while (t+1)**3<=4*n:t+=1
        A=t*t//4; D=2*A; T=3*t//2-1
        assert (A-1+n*T)//D==old
        assert (n-3)//2 < min(old,(n-1)//2)
    print('PASS',count,'direct gcd controls,',positive,'nonempty; two strict residual-root/Stepanov capacity controls')


if __name__=='__main__':
    certificate()
    direct()
