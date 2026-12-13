#!/usr/bin/env python3
"""Exact evaluation of the matched and opposite symbols in O_K/J."""
from math import gcd, isqrt
from sympy import cyclotomic_poly, jacobi_symbol


def run():
    count = 0
    for q in (5, 7, 13, 17, 19, 23):
        n = q*q
        u,v = 0,0
        for j in range(n-q,-1,-1):
            u,v = (1<<(n-q-j) if j%q==0 else 0)-12*v, u-3*v
        V,r = divmod(u*u-3*u*v+12*v*v,1<<(n-q))
        assert r==0 and V%8==1 and gcd(v,V)==1
        if q>11 and jacobi_symbol(q,11)==-1:
            assert isqrt(V)**2!=V
        x = -u*pow(v,-1,V)%V
        assert (x*x+3*x+12)%V==0
        a = x*pow(2,-1,V)%V
        b = 3*pow(a,-1,V)%V
        assert (a+b)*2%V==(-3)%V
        assert sum(pow(a,q*i,V) for i in range(q))%V==0
        opposite_negative = []
        extra = {2*n:2, 3*n:3, 4*n:2, 5*n:5, 6*n:1, 7*n:7, 11*n:11, q*n:q}
        for d in sorted(set(range(1,25))|{2*q,3*q}|set(extra)):
            y,z = 0,0
            for c in cyclotomic_poly(d,polys=True).all_coeffs():
                y,z = (y*a+int(c))%V,(z*b+int(c))%V
            expect = jacobi_symbol(q,11) if d==1 else jacobi_symbol(extra.get(d,1),V)
            assert jacobi_symbol(y,V)==expect, (q,d)
            if 2<=d<=12 and jacobi_symbol(z,V)==-1:
                opposite_negative.append(d)
            count += 1
        if q==13:
            assert {7,8,9,11}.issubset(opposite_negative)
        print(f"q={q}; A_1 sign={jacobi_symbol(q,11)}; opposite negative d≤12: {opposite_negative}")
    print("exact matched controls:",count)


if __name__=="__main__":
    run()
