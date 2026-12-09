#!/usr/bin/env python3
"""Exact arithmetic checks for the 11-adic fifth-band singular classes."""
from math import isqrt
import argparse

P = 11
P2 = 121
NONSQUARE_CUBE_DIGITS = {0, 1, 2, 3, 5, 6, 9, 10}
LINEAR = [
    (4, 8, 5, 8, 6, 4, 1, 8, 5, 9, 8),
    (5, 9, 6, 9, 7, 5, 2, 9, 6, 10, 9),
]
CUBE_NORM = [
    (10, 6, 10, 6, 9, 10, 7, 4, 4, 6, 10),
    (3, 9, 3, 6, 6, 3, 9, 9, 1, 9, 3),
]


def euler(n):
    r = pow(n % P, 5, P)
    return -1 if r == P-1 else r


def cube_pow(j):
    return ((1, 0), (0, 1), (-1, -1))[j % 3]


def expanded_prefix(e, b, cube):
    """Unblocked direct sum of active coefficients modulo 121."""
    mod = P2
    const = P if e == 1 else 0
    value = [const, 0]
    for j in range(1, 55+b+1):
        # Scale by 11^e and write k=j*11^(e-1).
        scale, denominator = (1, j//P) if j%P==0 else (P, j)
        coeff = scale * pow(denominator, -1, mod)
        if cube:
            a, c = cube_pow(j * pow(P, e-1, 3))
        else:
            a, c = pow(81, j * pow(P, e-1, 5), mod), 0
        value[0] = (value[0]+coeff*a) % mod
        value[1] = (value[1]+coeff*c) % mod
    assert all(v%P == 0 for v in value)
    return tuple(v//P for v in value)


def norm_pair(v):
    a,b=v
    return (a*a-a*b+b*b)%P


def check_digits():
    total = 0
    for e in (1, 2, 3, 4):
        for b in range(11):
            lin = expanded_prefix(e,b,False)[0]
            c = expanded_prefix(e,b,True)
            assert lin == LINEAR[int(e == 1)][b] != 0
            assert norm_pair(c) == CUBE_NORM[int(e == 1)][b] != 0
            total += 2
    return total


def convolution(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] = (c[i+j]+x*y)%P
    return c


def divmod_monic(f,g):
    a=list(f)
    q=[0]*max(0,len(a)-len(g)+1)
    for i in range(len(q)-1,-1,-1):
        c=a[i+len(g)-1]
        q[i]=c
        for j,y in enumerate(g):
            a[i+j]=(a[i+j]-c*y)%P
    return q,a[:len(g)-1]


def add(a,b):
    return [(x+y)%P for x,y in zip(a,b)]


def geom_mod(n,f):
    d=len(f)-1
    one=[1]+[0]*(d-1)
    zero=[0]*d
    X=[0,1]+[0]*(d-2)
    def mul(a,b):
        return divmod_monic(convolution(a,b),f)[1]
    power, geom=one,zero
    for bit in bin(n)[2:]:
        geom=add(geom,mul(power,geom))
        power=mul(power,power)
        if bit=='1':
            geom=add(geom,power)
            power=mul(power,X)
    return geom


def determinant(A):
    d=len(A)
    z=1
    for i in range(d):
        j=next((j for j in range(i,d) if A[j][i]),None)
        if j is None:
            return 0
        if j!=i:
            A[i],A[j]=A[j],A[i]
            z=-z
        a = A[i][i]
        z=z*a%P
        ai=pow(a,-1,P)
        for j in range(i+1,d):
            c=A[j][i]*ai
            A[j]=[(x-c*y)%P for x,y in zip(A[j],A[i])]
    return z


def complementary_resultant(n):
    """Res(G_n/S, H5), using an independent quotient determinant."""
    L = n%5==0
    C = n%3==0
    S = [1]
    if L: S=convolution(S,[-4,1])
    if C: S=convolution(S,[1,1,1])
    H = [0]+[5*pow(j,-1,P)%P for j in range(1,6)]
    Q,rem = divmod_monic(geom_mod(n,convolution(H,S)),S)
    assert all(x==0 for x in rem)
    d=len(H)-1
    cols = [divmod_monic([0]*i+Q,H)[1] for i in range(d)]
    degree_q = n-len(S)
    # determinant computes Res(monic H,Q); restore orientation and scale.
    return determinant(cols)*(-1)**(d*degree_q)*pow(pow(5,-1,P),degree_q,P)%P


def full_coefficients(e,n,cube):
    """Optional independent check, no dropped coefficient indices."""
    value=[pow(P,e,P2),0]
    for j in range(1,n+1):
        k=j
        v=0
        while k%P==0:
            k//=P
            v+=1
        coeff=pow(P,e-v,P2)*pow(k,-1,P2)%P2
        if not coeff:
            continue
        a,b=cube_pow(j) if cube else (pow(81,j,P2),0)
        value[0]=(value[0]+coeff*a)%P2
        value[1]=(value[1]+coeff*b)%P2
    assert all(x%P==0 for x in value)
    return tuple(x//P for x in value)


def check_root(e,s,full=False):
    n=s*s
    q=P**e
    assert n//q==5 and s%P!=0
    b=n//(q//P)-55
    L=s%5==0
    C=s%3==0
    comp=complementary_resultant(n)
    assert euler(comp)==(-1 if L else 1), (e,s,b,comp)
    lin,cu=1,1
    if L:
        lin=expanded_prefix(e,b,False)[0]
        if full: assert (lin,0)==full_coefficients(e,n,False)
    if C:
        cu=norm_pair(expanded_prefix(e,b,True))
        if full: assert cu==norm_pair(full_coefficients(e,n,True))
    valuation=int(L)+2*int(C)-e*(n-1)
    unit_sign=euler(comp*lin*cu)
    if not L and C and e>=2:
        assert (unit_sign==-1)==(b in NONSQUARE_CUBE_DIGITS)
    return valuation, unit_sign


if __name__ == '__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--full',action='store_true')
    args=parser.parse_args()
    print('independent first digit comparisons',check_digits())
    total=0
    for e in range(2,81):
        q=P**e
        for b in range(11):
            lo=isqrt((55+b)*(q//P)-1)+1
            hi=isqrt((56+b)*(q//P)-1)+1
            roots=range(lo|1,min(hi,lo+331),2)
            seen=set()
            for s in roots:
                cls=(s%3==0,s%5==0)
                if s%P and cls not in seen:
                    check_root(e,s,full=args.full and e<=4)
                    total+=1
                    seen.add(cls)
    print('independent complementary resultants',total)
    for s in (10035,10041,10227,10037,10045):
        n=s*s
        assert 6*2**26<=4*n<7*2**26
        v,u=check_root(7,s)
        print(f's={s} n={n} b={n//P**6-55} v+e(n-1)={v+7*(n-1)} unit sign={u}')
