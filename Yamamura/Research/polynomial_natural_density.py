#!/usr/bin/env python3
"""Finite checks only; does not verify the analytic density theorem."""
from math import gcd, isqrt, lcm
from sympy import primerange, factorint, n_order, Poly, symbols
from sympy.ntheory.modular import crt


def chi(a, p):
    x = pow(a % p, (p-1)//2, p)
    return -1 if x == p-1 else x


def P(coeff, t):
    y = 0
    for a in reversed(coeff):
        y = y*t+a
    return y


def subgroup_checks():
    tables = comparisons = good = 0
    for p in primerange(200, 10000):
        p = int(p)
        fs = factorint(p-1)
        Q = int(max(fs))
        if Q*Q <= p:
            continue
        o = int(n_order(2, p))
        if o % Q:
            continue
        for ell0 in fs:
            ell = int(ell0)
            if ell < 5 or ell == Q or fs[ell] != 1 or o % ell:
                continue
            b = o//(ell*Q)
            assert gcd(ell, b*Q) == gcd(Q,b) == 1
            g = pow(2, o//ell * pow(o//ell,-1,ell), p)
            h = pow(2, o//Q * pow(o//Q,-1,Q), p)
            H = [pow(h,j,p) for j in range(Q)]
            for coeff in [(0,0,1),(1,4),(1,0,4),(1,-4,0,4),(1,0,0,0,4)]:
                d = len(coeff)-1
                if coeff[-1] % ell == 0 or coeff[-1] % Q == 0:
                    continue
                for reduced in (False,True):
                    T = list(range(1 if reduced else 0,ell)); L=len(T)
                    vals = [pow(g,P(coeff,t)%ell,p) for t in T]
                    for u in [1,2,3]:
                        ss = 0
                        for x in H:
                            chars = [chi(3*(1+u*x*v),p) for v in vals]
                            S=sum(chars); Z=chars.count(0)
                            assert Z <= d
                            ss += S*S
                            if 4*abs(S)<=L and 4*d<=L:
                                assert 4*chars.count(-1)>=L and 4*chars.count(1)>=L
                                good+=1
                        # Exact rational upper bound, replacing sqrt(p) by its ceiling.
                        B = 2*(isqrt(p)+1)+1
                        assert ss <= d*L*Q+L*L*B
                        tables += 1
                    # CRT exponent decomposition on each of the two large-prime restrictions.
                    for t in range(1,15):
                        r = P(coeff,t)
                        a = pow(2, (o//b)*pow(o//b,-1,b)*(r%b),p) if b>1 else 1
                        assert pow(2,r%o,p)==a*pow(h,r%Q,p)*pow(g,r%ell,p)%p
                        comparisons += 1
            if tables>=1500:
                print('subgroup tables, CRT checks, good cells:',tables,comparisons,good)
                return
    print('subgroup tables, CRT checks, good cells:',tables,comparisons,good)


def direct_resultants():
    x=symbols('x'); count=negative=positive=0
    for p in (5,7,11,13,17,19,23,29,31):
        for e in (1,2):
            q=p**e
            if 2*q>500: continue
            for n in range(2*q+(1-2*q)%4,min(3*q,501),4):
                if n%p==0: continue
                # Keep independent uncompressed resultants at a representative sample.
                if n>2*q+16: continue
                G=Poly.from_list([1]*n,x,modulus=p)
                A=Poly(x**q+pow(2,-1,p)*x**(2*q),x,modulus=p)
                r=int(G.resultant(A.rem(G)))%p
                pred=(pow(2,n,p)+1)*pow(3*pow(2,n-1,p),-1,p)%p
                assert r==pred
                assert chi(n*r,p)==chi(3*n*(pow(2,n,p)+1),p)
                count+=1; negative+=chi(n*r,p)==-1; positive+=chi(n*r,p)==1
    print('direct resultants, negative, positive:',count,negative,positive)


if __name__=='__main__':
    subgroup_checks(); direct_resultants()
