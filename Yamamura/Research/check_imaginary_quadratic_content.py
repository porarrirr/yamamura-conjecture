#!/usr/bin/env python3
"""Exact quadratic content and dyadic digits for Q3 imaginary prime powers."""
from math import gcd, isqrt, lcm
import sys

from flint import ctx, fmpz_mod_poly_ctx, fmpz_poly, nmod_poly
from sympy import factorint, jacobi_symbol, primerange, primitive_root


def halforbit(poly, d, q, make):
    stride = d // q
    phi = make([int(i % stride == 0) for i in range(d - stride + 1)])
    g = int(primitive_root(d))
    degree = d - stride
    assert all(pow(g, degree // p, d) != 1 for p in map(int, factorint(degree)))
    h = g*g % d

    def shift(B, z):
        a = [0] * d
        for j, c in enumerate(B.coeffs()):
            a[j * z % d] = c
        return make(a) % phi

    A = poly % phi

    def prod(k):
        if k == 1:
            return A
        t = k // 2
        B = prod(t)
        C = B * shift(B, pow(h, t, d)) % phi
        if k % 2:
            C = C * shift(A, pow(h, 2*t, d)) % phi
        return C

    return prod(degree // 2)


def combine(a, b, q):
    x, y = a
    z, t = b
    return x*z - ((q+1)//4)*y*t, x*t + y*z + y*t


def coeffs(poly, q, d):
    stride = d // q
    assert q % 4 == 3
    # omega = 1 + sum of the nonzero quadratic-residue powers;
    # its support has no exponent d-stride because -1 is a nonresidue.
    b = poly[stride]
    a = poly[0] - b
    assert all(poly[j] == (a+b if j == 0 else
                           (b if j%stride == 0 and pow(j//stride, (q-1)//2, q) == 1 else 0))
               for j in range(d-stride))
    return int(a), int(b)


def shape(q, e):
    n = q**e
    M = 1 << (n.bit_length()-1)
    assert e >= 2 and e % 2 == 0 and 6*M <= 4*n < 7*M and M >= 8
    return n, M


def dyadic(q, e):
    n, M = shape(q, e)
    C = fmpz_mod_poly_ctx(8)
    # Compute directly from all coefficients of M*F_n using their 2-parts,
    # then divide out the leading monomial X^M modulo X^d-1.
    terms = [(0, M)]
    for j in range(1, n+1):
        v = j & -j
        if M // v < 8:
            terms.append((j, M//v * pow(j//v, -1, 8)))
    T = (1,0)
    want = (3 if q==3 or q%24 in (19,23) else 7)
    for j in range(1, e+1):
        d = q**j
        row = [0] * d
        for i, c in terms:
            row[(i-M)%d] += c
        w = coeffs(halforbit(C(row),d,q,C),q,d)
        T = tuple(x%8 for x in combine(T,w,q))
        if (q != 3 and j >= 2) or (q == 3 and j >= 3):
            assert tuple(x%8 for x in w) == (5,0)
    assert T == (want,0)
    return want


def exact(q, e):
    n, M = shape(q, e)
    L = lcm(*range(1,n+1))
    A = [L]+[L//i for i in range(1,n+1)]
    T = (1,0)
    for j in range(1,e+1):
        d = q**j
        row = [0]*d
        for k,c in enumerate(A):
            row[(k-M)%d] += c
        T = combine(T,coeffs(halforbit(fmpz_poly(row),d,q,fmpz_poly),q,d),q)
        print("exact conductor",d,"done",flush=True)
    a,b=T
    g=gcd(a,b)
    P=a*a+a*b+((q+1)//4)*b*b
    square = isqrt(P)**2 == P
    assert g%2 and g%q and (a%8,b%8)==(dyadic(q,e),0)
    print("n / coefficient bits / norm bits:",n,abs(a).bit_length(),abs(b).bit_length(),P.bit_length(),flush=True)
    print("content / (q/content) / norm square:",g,int(jacobi_symbol(q,g)),square,flush=True)
    if q == 7 and e == 2:
        psi = fmpz_poly([1]*n)
        assert psi.resultant(fmpz_poly(A)) == P
    return g,P


def depth(n,p,a,G):
    f=G.degree()
    for k in range(2,12):
        m=p**k
        C=fmpz_mod_poly_ctx(m)
        B=C([int(c) for c in G.coeffs()])
        x=C([0,1])
        exp=p**(f*((k+f-2)//f))
        y=x.pow_mod(exp,B)
        assert y.pow_mod(n,B).is_one()
        z=y.pow_mod(pow(p**a,-1,n),B)
        step=p**max(0,a-k+1)
        r=z.pow_mod(step,B)
        coeff=[]
        for i in range(1,n//step+1):
            j=i*step; u=j; w=p**a
            while u%p==0: u//=p;w//=p
            coeff.append((w*pow(u,-1,m))%m)
        V=C([p**a]+coeff).compose_mod(r,B)
        if not V.is_zero():
            d=min(next(i for i in range(k) if int(c)%p**(i+1)) for c in V.coeffs() if c)
            assert d>0
            return d
    raise ArithmeticError("increase exact depth",p,G)

def below(q,e):
    n,_=shape(q,e)
    rows=[]; count=0
    for pp in primerange(3,n//2+1):
        p=int(pp)
        if p==q or jacobi_symbol(q,p)!=-1: continue
        count+=1
        M=p;a=1
        while M*p<=n: M*=p;a+=1
        x=nmod_poly([0,1],p)
        H=nmod_poly([pow(j,-1,p) for j in range(1,n//M+1)],p)
        D=H.gcd(x.pow_mod(n,H)-1)
        if D.degree()<=0: continue
        totals={}; details=[]
        for G,_ in D.factor()[1]:
            if G==x-1:continue
            d=n
            while x.pow_mod(d//q,G).is_one():d//=q
            inert=(p%4==1)
            dep=depth(n,p,a,G)
            f=G.degree()
            if inert:
                assert f%2==0
                label=0
            else:
                assert f%2==1
                r=x.pow_mod(d//q,G)
                gauss=nmod_poly([],p)
                for u in range(1,q):
                    gauss=(gauss+(1 if pow(u,(q-1)//2,q)==1 else -1)*r.pow_mod(u,G))%G
                assert gauss.degree()==0 and int(gauss[0])**2%p==(-q)%p
                label=int(gauss[0])
            totals[label]=totals.get(label,0)+dep*(f//2 if inert else f)
            details.append((d,f,dep,label))
        gval=totals.get(0,0) if p%4==1 else min(totals.values()) if len(totals)==2 else 0
        if details: rows.append((p,gval,details))
    return count,rows


if __name__ == "__main__":
    ctx.threads=4
    if len(sys.argv)>1:
        exact(int(sys.argv[1]),2)
    else:
        for q,e in [(3,8),(7,2),(59,2),(79,2),(83,2),(163,2),(167,2)]:
            print(q,e,dyadic(q,e),flush=True)
        g, P = exact(7, 2)
        assert g == 1 and P.bit_length() == 3425 and isqrt(P)**2 != P
        cases = [
            (3, 8, 233, [(487, 0, [(243, 1, 1, 465)])]),
            (7, 2, 5, []),
            (59, 2, 141, [(827, 0, [(59, 1, 1, 57)])]),
            (79, 2, 232, []),
            (83, 2, 240, [(167, 0, [(83, 1, 1, 90)])]),
            (163, 2, 783, []),
            (167, 2, 809, []),
            (223, 2, 1382, []),
            (227, 2, 1408, []),
            (239, 2, 1559, [(479, 0, [(239, 1, 1, 146)])]),
        ]
        for q, e, count, rows in cases:
            assert below(q, e) == (count, rows)
        print("all below-degree marked content rows PASS", flush=True)
