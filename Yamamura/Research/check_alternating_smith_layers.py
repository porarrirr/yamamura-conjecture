#!/usr/bin/env python3
"""Check the alternating invariant-factor identities and independent actual norm rows."""
from itertools import combinations_with_replacement, product
import sympy as sp


def check_rows(rows):
    lengths = sorted((v for row in rows for v in row), reverse=True)
    layers = [sum(v >= j for v in lengths) for j in range(1, max(lengths, default=0)+1)]
    odd = sum(b % 2 for b in layers)
    alt = sum((-1)**i * v for i,v in enumerate(lengths))
    assert alt == odd and 0 <= alt <= max(lengths, default=0)
    assert sum(lengths) - alt == 2*sum(lengths[1::2])
    profiles = [[sum(v>=j for v in row) for j in range(1,len(layers)+1)] for row in rows]
    E = min(sum(sum(sign*b[j] for sign,b in zip(signs,profiles))**2 for j in range(len(layers)))
            for signs in product((-1,1),repeat=len(rows)))
    assert E >= odd and (E-odd)%4 == 0
    return alt,E


def v_p(a,p):
    assert a != 0
    v=0
    while a%p==0:
        a//=p;v+=1
    return v


def actual_row(n,p):
    # Independent exact integer resultants and mod-p gcd, not the local formula.
    # When total valuation equals the mod-p nullity, all positive Smith exponents are 1.
    X=sp.Symbol('X'); L=int(sp.ilcm(*range(1,n+1)))
    A=sp.Poly(L+sum(L//k*X**k for k in range(1,n+1)),X)
    rows=[]
    for d in sp.divisors(n)[1:]:
        phi=sp.Poly(sp.cyclotomic_poly(d,X),X)
        g=sp.gcd(sp.Poly(phi,modulus=p),sp.Poly(A,modulus=p)).degree()
        if g:
            R=int(sp.resultant(phi,A.rem(phi)))
            assert v_p(R,p)==g,(n,p,d,g,v_p(R,p))
        rows.append([1]*g)
    return rows


def main():
    profiles=list(combinations_with_replacement(range(4),3))
    count=0
    for rows in product(profiles,repeat=3):
        check_rows(rows);count+=1
    for n,p,expected in [(25,31,(0,4)),(25,7,(0,0)),(49,19,(0,0)),(225,3,(0,16))]:
        rows=actual_row(n,p)
        got=check_rows(rows)
        assert got==expected,(n,p,rows,got,expected)
        print('actual',n,p,[len(r) for r in rows],got)
    n_char=0
    for D in range(9,50001,8):
        if any(e>1 for e in sp.factorint(D).values()):
            continue
        p=next(p for p in sp.primerange(3,D+1) if sp.jacobi_symbol(D,p)!=1)
        assert p*p<=D,(D,p)
        n_char+=1
    print('PASS',count,'synthetic profiles, 4 actual rows,',n_char,'elementary character bounds')


if __name__=='__main__':
    main()
