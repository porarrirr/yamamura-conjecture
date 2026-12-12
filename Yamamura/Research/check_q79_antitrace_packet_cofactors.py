#!/usr/bin/env python3
"""Optional exact large-packet replay for the 79² anti-trace signs.

Requires the pinned relative-channel and Gaussian period helpers in the
paper note.  Omit --relative-constant to rebuild from the harmonic coefficients.
"""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import islice
from math import isqrt, lcm, prod
from pathlib import Path

from flint import fmpz, fmpz_poly
from sympy import jacobi_symbol

from check_q79_relative_base import Packet, folded, relative_constant_channel
from check_q79_period_compression import descend
from check_quadratic_antitrace_hilbert import primes_to


def progression(q, bound):
    """Every prime p=1 mod q (q odd) through the inclusive bound."""
    s=2*q
    N=(bound-1)//s
    flags=bytearray(b'\1')*(N+1)
    flags[0]=0
    for p in primes_to(isqrt(bound)):
        if s%p==0:
            continue
        a=(-pow(s,-1,p))%p
        if 1+s*a==p:
            a+=p  # Do not remove the sieving prime itself.
        if a<=N:
            flags[a::p]=b'\0'*((N-a)//p+1)
    return (1+s*i for i,b in enumerate(flags) if b)


def digest(x):
    return sha256(int(x).to_bytes((x.bit_length()+7)//8,'big')).hexdigest()


def check_census(cofactor, q, bound):
    seq=progression(q,bound)
    count=0
    while block:=list(islice(seq,12000)):
        count+=len(block)
        assert cofactor.gcd(fmpz(prod(block)))==1
    return count


def norm(pair):
    """The quadratic period eta has eta²=-eta-20."""
    a,b=pair
    return a*a-a*b+20*b*b


def conjugate(pair):
    a,b=pair
    return a-b,-b


def eta_coefficient(P,Q):
    a,b=P
    c,d=Q
    return a*d+b*c-b*d


def packet_cofactors(path=None):
    q=79
    n=q*q
    L=lcm(*range(1,n+1))
    _,cl=descend(q,2,(folded(n,q,L),fmpz_poly()))
    lower=-cl[0][1],cl[0][0]-cl[0][1]
    if path is None:
        top=Packet(n)
        A,_=relative_constant_channel(top,(top.reduce(folded(n,n,L)),fmpz_poly()),q)
    else:
        A=fmpz_poly([fmpz(s) for s in path.read_text().splitlines()])
    E,cols=descend(q,6,(A,fmpz_poly()))
    c=E.jmul(E.jmul(cols,E.tr(cols,2)),E.tr(cols,4))[0]
    assert all(c[i]==c[i%2] for i in range(6))
    upper=-c[1],c[0]-c[1]
    W,V=norm(lower),norm(upper)
    assert (W.bit_length(),V.bit_length())==(701806,55442837)
    digests=digest(W),digest(V)
    assert digests==(
        "d112af1865162bfffefc906aadb9dd792816fb1f662c6021b2dcdec165e8a3a9",
        "93d5eb992d73244ac18b808ba447be8c405a8a94abb4f36d0b12d8697a680304",
    )
    print("norms:",*digests,flush=True)
    assert W%317==0 and W%317**2!=0 and V%137303==0 and V%137303**2!=0
    assert W.gcd(V)==1
    co=(W//317,V//137303)
    assert not co[1].is_square()
    R,S=79*eta_coefficient(lower,upper),79*eta_coefficient(lower,conjugate(upper))
    signs=tuple(tuple(int(jacobi_symbol(int(Z%M),int(M))) for Z in (R,S)) for M in co)
    opposition=(int(jacobi_symbol(int(V%co[0]),int(co[0]))),
               int(jacobi_symbol(int(-W%co[1]),int(co[1]))))
    assert opposition==(-1,1) and signs==((1,-1),(1,1))
    print("anti-trace signature products:",signs,"opposition:",opposition,flush=True)
    counts=tuple(check_census(M,d,10**10) for M,d in zip(co,(q,n)))
    assert counts==(5_835_367,73_916)
    print("progression counts through 10^10:",counts,flush=True)
    return signs


if __name__=='__main__':
    parser=ArgumentParser(__doc__)
    parser.add_argument('--relative-constant',type=Path)
    args=parser.parse_args()
    packet_cofactors(args.relative_constant)
