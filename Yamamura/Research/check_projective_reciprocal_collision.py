from itertools import product
from math import gcd, isqrt, lcm
import sympy as S


def exact_index(n, d, e):
    x, y = S.symbols('x y')
    L = lcm(*range(1, n + 1))
    def value(z, c, inverse=False):
        pol = S.Poly(L + sum((L // i) * z**(((-i if inverse else i) % c)) for i in range(1, n+1)), z)
        return pol.rem(S.Poly(S.cyclotomic_poly(c, z), z)).as_expr()
    pd, pe = S.cyclotomic_poly(d, x), S.cyclotomic_poly(e, y)
    a, ai = value(x, d), value(x, d, True)
    b, bi = value(y, e), value(y, e, True)
    D = a*bi - b*ai
    full = abs(int(S.resultant(pd, S.resultant(pe, D, y), x)))
    den = abs(int(S.resultant(pd, S.cyclotomic_poly(e, x), x)))**3
    assert full and full % den == 0
    W = isqrt(full // den)
    assert W*W == full // den and W % 2 == 1
    rd = abs(int(S.resultant(pd, a, x)))
    re = abs(int(S.resultant(pe, b, y)))
    g = gcd(rd, re)
    while gcd(g, n)>1:
        g //= gcd(g,n)
    assert W % g == 0
    return W.bit_length()


def split_row(n,p,r,d,e,band=None):
    assert S.isprime(p) and pow(r,lcm(d,e),p)==1
    c=lcm(d,e)
    assert all(pow(r,c//q,p)!=1 for q in S.factorint(c))
    if band is None:
        assert p>n
        m=n; pe=1; constant=1
    else:
        pe=1
        while pe*p<=n: pe*=p
        m=n//pe; constant=0
        assert m==band and m<p
    inv=[0]+[pow(i,-1,p) for i in range(1,m+1)]
    vals=[0]*c
    for j in range(c):
        z=pow(r,j*pe,p); a=0
        for i in range(m,0,-1): a=(a+inv[i])*z%p
        vals[j]=(a+constant)%p
    ds=[j for j in range(1,c) if c//gcd(j,c)==d]
    es=[j for j in range(1,c) if c//gcd(j,c)==e]
    C=sum(vals[j]==vals[k] for j in ds for k in es)
    R=sum(vals[j]*vals[-j]%p==vals[k]*vals[-k]%p for j in ds if 2*j<c for k in es if 2*k<c)
    W=sum((vals[j]*vals[-k]-vals[k]*vals[-j])%p==0 for j in ds if 2*j<c for k in es)
    return C,R,W,sum(vals[j]==0 for j in ds),sum(vals[k]==0 for k in es)


def main():
    for a,ai,b,bi in product(range(8),repeat=4):
        assert min(a+bi,b+ai)>=min(a,b)+min(ai,bi)
        assert min(a+bi,b+ai)+min(a+b,ai+bi)>=min(a+ai,b+bi)
    print('4096 valuation quadruples passed')
    for n,d,e in [(9,3,9),(15,3,5),(15,3,15),(25,5,25)]:
        print('exact index',n,d,e,exact_index(n,d,e),'bits')
    for n,p,r,d,e,expected in [(441,883,4,7,441,(1,1,0)),(441,883,4,21,49,(1,1,0)),(441,2647,729,21,147,(2,1,0))]:
        assert all(pow(r,n//q,p)!=1 for q in S.factorint(n)) and pow(r,n,p)==1
        row=split_row(n,p,pow(r,n//lcm(d,e),p),d,e)
        assert row[:3]==expected and not(row[3] and row[4])
        print('strict triple-index filter',n,p,d,e,row)
    n=3579**2; p=19; r=pow(int(S.primitive_root(p)),2,p)
    row=split_row(n,p,r,3,9,band=5)
    assert row[3]>0 and row[4]>0 and row[2]>0
    print('known actual collision retained',n,p,row)


if __name__=='__main__': main()
