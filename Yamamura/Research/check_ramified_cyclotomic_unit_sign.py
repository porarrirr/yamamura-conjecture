from math import lcm, isqrt
from fractions import Fraction
import sympy as S

X = S.symbols('x')

def unit_character(a, p):
    assert a
    while a % p == 0:
        a //= p
    return pow(a % p, (p-1)//2, p)

def geom(n):
    return S.Poly.from_list([1]*n, X, domain=S.ZZ)

def check_norm(n, p):
    N = n
    while N % p == 0:
        N //= p
    L = lcm(*range(1, n+1))
    F = S.Poly.from_list([L//j for j in range(n,0,-1)]+[L], X, domain=S.ZZ)
    A = int(geom(n).resultant(F))
    B = int(geom(N).resultant(F))
    assert A and B and A % B == 0
    assert unit_character(A//B,p) == 1
    assert unit_character(A,p) == unit_character(B,p)
    return unit_character(A,p)

def seed(n,p):
    assert p > n and all(p%d for d in range(2,isqrt(p)+1))
    h = sum((Fraction(1,j) for j in range(1,n+1)),Fraction())
    assert h.numerator % p == 0 and h.denominator % p != 0
    H = S.Poly.from_list([pow(j,-1,p) for j in range(n,0,-1)],X,modulus=p)
    G = S.Poly.from_list([1]*n,X,modulus=p)
    rho = int(G.resultant(H)) % p
    assert pow(rho,(p-1)//2,p) == p-1
    return rho

if __name__ == '__main__':
    cases = [(9,3),(25,5),(49,7),(81,3),(15,3),(15,5),(21,3),(21,7),(27,3),(45,3),(45,5),(63,3),(63,7),(75,3),(75,5)]
    for n,p in cases:
        print('exact norm',n,p,check_norm(n,p),flush=True)
    assert seed(9,7129) == 2860
    n = 9*7129**2
    t = 1 << (n.bit_length()-1)
    assert 6*t <= 4*n < 7*t
    print('singular seed',9,7129,2860,'hard descendant',n)
    print('PASS',len(cases),'exact resultant comparisons')
