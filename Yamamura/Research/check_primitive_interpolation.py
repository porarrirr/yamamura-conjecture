"""Exact finite checks for primitive-norm interpolation and factorwise dyadic classes.
Run: python3 Yamamura/Research/check_primitive_interpolation.py
Requires SymPy 1.14.0; no floating point arithmetic in the checks.
"""
import math
import sympy as sp

X = sp.Symbol('X')

def phi(q, j):
    d = q**j
    return sp.Poly(sum(X**(i*(d//q)) for i in range(q)), X)

def reduced(q, j, v):
    d = q**j
    f = d-d//q
    w = [0]*d
    for i, c in enumerate(v):
        w[i%d] += c
    for i in range(f, d):
        for h in range(q-1):
            w[i-f+h*(d//q)] -= w[i]
    return sp.Poly.from_list(w[:f][::-1], X)

def strip(g, lcm):
    while g and (h := math.gcd(g, lcm)) > 1:
        g //= h
    return g

def block_norm(n, q, j, t, r):
    L = q**(j-t)
    M = n//L
    c = math.lcm(*range(1, n+1))
    if r == 0:
        coeff = [c]+[c//(L*h) for h in range(1,M+1)]
    else:
        coeff = [c//(r+L*h) for h in range(M)]
    return abs(int(sp.resultant(phi(q,t), reduced(q,t,coeff))))

def dyadic_expected(n, q, j):
    Q = 1 << (n.bit_length()-1)
    band = (4*n//Q)-4
    if j == 1:
        return ([7,3,5,5] if q == 3 else [3,7,1,5])[band]
    if q == 3 and j == 2:
        return [5,5,5,1][band]
    return 1

def dyadic_direct(n, q, j):
    e = n.bit_length()-1
    v = [pow(2,e,8)]
    for k in range(1,n+1):
        h = (k & -k).bit_length()-1
        v.append((2**(e-h)*pow(k>>h,-1,8))%8)
    g = reduced(q,j,v)
    return int(sp.resultant(phi(q,j),g))%8

def valuation(n,q):
    t=0
    while n%q==0:
        n//=q;t+=1
    return t

def scan():
    # Independent exact finite-field gcd at every prime in (n,3n].
    tested=hits=0
    for q,a in [(3,2),(3,3),(3,4),(5,2),(5,3),(7,2),(11,2)]:
        n=q**a
        for p in sp.primerange(n+1,3*n+1):
            p=int(p)
            b=int(sp.n_order(p,q))
            residue=pow(p,b,q**(a+1))-1
            t=valuation(residue,q) if residue else a+1
            F=sp.Poly.from_list([pow(k,-1,p) for k in range(n,0,-1)]+[1],X,modulus=p)
            for j in range(1,a+1):
                g=sp.gcd(F,sp.Poly(phi(q,j),X,modulus=p))
                tested+=1
                if g.degree()>0:
                    hits+=1
                    assert 2*max(0,j-t)<a or j<=t,(q,a,p,j,t)
    return tested,hits

def main():
    checks=0
    for n in range(9,202,2):
        for q,jmax in sp.factorint(n).items():
            for j in range(1,jmax+1):
                assert dyadic_direct(n,q,j)==dyadic_expected(n,q,j),(n,q,j)
                checks+=1
    print('dyadic exact resultant comparisons:',checks)
    for q,a,t in [(3,3,2),(3,4,3),(3,5,3),(3,5,4),(3,6,4),(5,3,2),(7,3,2)]:
        n=q**a
        c=math.lcm(*range(1,n+1))
        g=math.gcd(block_norm(n,q,a,t,0),block_norm(n,q,a,t,1))
        assert strip(g,c)==1,(q,a,t)
        print('block norm gcd stripped = 1:',q,a,t)
    # Positive split prime witnesses (and nonsingular other levels) from #53.
    for p in [163,25111]:
        n=81;F=sp.Poly.from_list([pow(k,-1,p) for k in range(n,0,-1)]+[1],X,modulus=p)
        ds=[sp.gcd(F,sp.Poly(phi(3,j),X,modulus=p)).degree() for j in range(1,5)]
        assert ds[:3]==[0,0,0] and ds[3]>0
        print('split-prime positive control:',p,ds)
    print('finite-field comparisons, hits:',scan())

if __name__=='__main__':main()
