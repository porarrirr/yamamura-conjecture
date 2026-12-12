"""Exact relative norm folds and cross-support cuts, without factoring."""
from pathlib import Path
from sys import argv
from time import monotonic
from flint import fmpz, fmpz_poly
from sympy import factorint, primitive_root
from check_mixed_inert_packet_overlap import N, folded, phi, saturate


def reduce_poly(A,d,C):
    if A.degree()<C.degree():
        return A
    c=A.coeffs()
    if len(c)>d:
        for j in range(d,len(c)):
            c[j%d]+=c[j]
        del c[d:]
    return fmpz_poly(c)%C


def translate(A,g,d,C):
    c=[0]*d
    for j,a in enumerate(A.coeffs()):
        c[j*g%d]=a
    return reduce_poly(fmpz_poly(c),d,C)


def orbit(A,g,k,d,C):
    if k==1:return A
    l=k//2
    H=orbit(A,g,l,d,C)
    Z=reduce_poly(H*translate(H,pow(g,l,d),d,C),d,C)
    return reduce_poly(Z*translate(A,pow(g,k-1,d),d,C),d,C) if k%2 else Z


def relative(d,A):
    C=fmpz_poly(phi(d))
    A=reduce_poly(A,d,C)
    if d==1:
        assert A.degree()<=0
        return A[0]
    fs=factorint(d)
    for p,e in fs.items():
        if e>1:
            B=orbit(A,1+d//p,p,d,C)
            c=B.coeffs()
            assert all(a==0 for j,a in enumerate(c) if j%p)
            return relative(d//p,fmpz_poly(c[::p]))
    for p in fs:
        m=d//p
        g=1+m*((int(primitive_root(p))-1)*pow(m,-1,p)%p)
        A=orbit(A,g,p-1,d,C)
    assert A.degree()<=0
    return A[0]


if __name__=='__main__':
    W,Q,r=[fmpz(int(s,16)) for s in Path('/tmp/yam33-chart.hex').read_text().splitlines()]
    numbers=[int(v) for v in argv[1:]]
    for d in numbers:
        assert N%d==0 and d not in (1,33)
        t=monotonic()
        B=relative(d,fmpz_poly(folded(d)))
        assert B>0
        H=Q.gcd(B)
        print('exact cross',d,'norm bits',B.bit_length(),'gcd bits',H.bit_length(),'seconds',round(monotonic()-t,2),flush=True)
        Q=saturate(Q,H)
    print('exact surviving bits',Q.bit_length(),'nonsquare',not Q.is_square(),flush=True)
