#!/usr/bin/env python3
"""Check rational packet rank and real-unit signs in the fixed joint windows."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from pathlib import Path
from runpy import run_path
import sys
from functools import lru_cache
from math import gcd

from flint import nmod_poly
from sympy import Poly, cyclotomic_poly, divisors, symbols

X = symbols("X")
B, E = 14228979681, 624115217
ORDERS = (9, 27, 63, 189)
CONTACTS = ((109,27,9,5,6), (109,80,27,5,72),
            (379,196,63,11,186), (379,225,189,5,299))
# p, exponent of leading p, leading digit, literal packet residues, mask.
MARKERS = (
    (13,1444748493,5,(8,11,4,11),4),
    (29,1100499304,24,(16,17,6,6),14),
    (37,1026250612,15,(3,31,23,6),13),
    (71,869337324,21,(1,7,51,38),6),
    (79,848094964,3,(9,67,19,50),15),
)
RAMIFIED = ((3,3373079619,1),(7,1904356540,6))


@lru_cache(None)
def atanh_log(x):
    assert 1 <= x <= 2
    z = (x-1)/(x+1)
    a = 2*sum((z**(2*i+1)/(2*i+1) for i in range(66)), Q(0))
    return a, a+2*z**133/(133*(1-z*z))


@lru_cache(None)
def bounds(n):
    k = n.bit_length()-1
    lo2, hi2 = atanh_log(Q(2))
    lo, hi = atanh_log(Q(n,1<<k))
    return k*lo2+lo, k*hi2+hi


def endpoint(b,p,e):
    lo,hi = bounds(b)
    l,h = bounds(p)
    return lo+e*l, hi+e*h


def check_exact_windows():
    L,U = endpoint(B,379,E)[0],endpoint(B+1,379,E)[1]
    for p,e,b,*_ in MARKERS + RAMIFIED:
        assert endpoint(b,p,e)[1] < L < U < endpoint(b+1,p,e)[0]


@lru_cache(None)
def cyclo(d):
    return Poly(cyclotomic_poly(d,X),X)


def harmonic(p,b):
    return [0]+[pow(i,-1,p) for i in range(1,b+1)]


def char(a,p):
    t = pow(int(a)%p,(p-1)//2,p)
    return -1 if t == p-1 else t


def check_rank():
    masks = []
    for p,e,b,values,mask in MARKERS:
        H = harmonic(p,b)
        f = Poly.from_list(H[::-1], X, modulus=p)
        Hm = nmod_poly(H,p)
        v = []
        flags = 0
        for i,(d,(known,*_)) in enumerate(zip(ORDERS,CONTACTS)):
            g = cyclo(d)
            u = int(g.set_modulus(p).resultant(f))%p
            gm = nmod_poly([int(a)%p for a in reversed(g.all_coeffs())],p)
            assert u != 0
            assert int(gm.resultant(Hm)) == u
            v.append(u)
            flags |= (char(u*known,p) == -1) << i
        assert tuple(v) == values and mask == flags
        masks.append(flags)
        print("rational marker",p,"band",b,"units",v,"row mask",flags)
    assert all(any((m & r).bit_count()%2 for r in masks[:4]) for m in range(1,16))
    assert masks[0]^masks[2]^masks[3] == masks[4]
    count = 0
    for word in range(16):
        negative = 1 - ((word & 0b1101).bit_count()%2)
        rows = [r + (16 if word>>i&1 else 0) for i,r in enumerate(masks[:4])]
        rows.append(masks[4]+16*negative)
        assert all(any((m & r).bit_count()%2 for r in rows) for m in range(1,32))
        count += 1
    assert count == 16


def check_unit_twists():
    for p,z,d,a,want in CONTACTS:
        assert pow(z,d,p) == 1
        assert all(pow(z,int(e),p) != 1 for e in divisors(d) if e!=d)
        assert gcd(a,d) == 1
        zph = cyclo(d)
        k = (a-1)//2
        I = Poly(sum(X**((i-k)%d) for i in range(a)),X).rem(zph)
        assert I == Poly(sum(X**((k-i)%d) for i in range(a)),X).rem(zph)
        assert zph.resultant(I) == 1
        u = int(I.eval(z))%p
        assert u == want and char(u,p)==-1
        assert u == pow(z,-k,p)*(1-pow(z,a,p))*pow(1-z,-1,p)%p
        print("real unit",d,"index",a,"contact prime/root",(p,z),"residue",u)
    for p,e,b in RAMIFIED:
        H = Poly.from_list(harmonic(p,b)[::-1],X,modulus=p)
        for d in ORDERS:
            while d%p==0:
                d//=p
            assert cyclo(d).set_modulus(p).gcd(H).degree()==0


def check_dyadic_literal():
    count = 0
    for n in range(9,301,2):
        P = 1 << (n.bit_length()-1)
        if not 3*P < 2*n:
            continue
        coeff = [P%4]
        for j in range(1,n+1):
            q = j & -j
            coeff.append((P//q)*pow(j//q,-1,4)%4)
        for d in divisors(n):
            if d<=1:
                continue
            g = nmod_poly([int(v)%4 for v in reversed(cyclo(d).all_coeffs())],4)
            x = nmod_poly([0,1],4)
            u = nmod_poly(coeff,4) * x.pow_mod((-P)%d,g) % g
            inv = nmod_poly([0,1],4)
            inv = inv.pow_mod(d-1,g)
            v = nmod_poly([],4)
            for c in reversed(u.coeffs()):
                v = (v*inv+int(c))%g
            h = x.pow_mod(P//2,g)+x.pow_mod((-P//2)%d,g)
            assert u == (1+2*h)%g and (u*v)%g == 1
            count += 1
    print("literal mod-4 packet controls",count)


def check_reordered_cube(directory):
    """Hold the p79 phase FIRST to realize either sign at that place."""
    paths = (("check_all_band_local_silence.py",
              "8814922e8cb9aa60311a5bbfbb71cee8a45333caf6f5fce4aaba082ac27c5214"),
             ("check_joint_angular_cube.py",
              "13f2cb61fa45395011c48242a9e4b1d8e7b35adb11dbe95cd40a8f60116dd8e7"))
    for name, digest in paths:
        assert sha256((directory/name).read_bytes()).hexdigest() == digest
    sys.path.insert(0,str(directory))
    a = run_path(str(directory/paths[1][0]))
    a["check_windows"]()
    r,T = a["merge"](a["S109"],a["T109"],a["S379"],a["T379"])
    states = {(): (r,T)}
    # Unlike #860, the rational row at 79 must be chosen before intersecting
    # the other periods. Choosing it last with those fixed prefixes can fail.
    sites = a["SITES"][-1:]+a["SITES"][:-1]
    for p,_,b in sites:
        H = a["harmonic"](b,p)
        U = a["lcm"](2,p-1,a["exponent_period"](H,p))
        nxt = {}
        for w,(r,T) in states.items():
            g = gcd(T,U)
            base = r%g
            found = {}
            for s in range(base,min(U,base+125*g),g):
                if s<=1 or not s%p:
                    continue
                n = s*s
                unit = a["get_unit"](n,p,H,a["geom_mod"](n,H,p))
                sign = char(unit,p)
                if sign and sign not in found:
                    a["check_site"](s,p,b,H,unit)
                    found[sign] = s
                if len(found)==2:
                    break
            assert len(found)==2, (p,w)
            for sign,s in found.items():
                r1,T1 = a["merge"](r,T,s,U)
                nxt[w+(sign,)] = (r1,T1)
        states = nxt
    assert set(states) == set(product((1,-1),repeat=9))
    for r,T in states.values():
        assert r%a["T109"] == a["S109"] and r%a["T379"] == a["S379"]
        assert 8*(E//2) > (2*(B+1)*(T+2)).bit_length()
    selected = [w for w in states if w[0] == -w[1]*w[3]*w[8]]
    assert len(selected)==256 and len({w[1:] for w in selected})==256
    print("reordered CRT: 512 complete sign vectors, 256 five-column choices")



if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--pinned-angular",type=Path)
    args = parser.parse_args()
    check_exact_windows()
    check_rank()
    check_unit_twists()
    check_dyadic_literal()
    if args.pinned_angular is not None:
        check_reordered_cube(args.pinned_angular)
