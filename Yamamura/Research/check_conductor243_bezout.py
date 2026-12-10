#!/usr/bin/env python3
"""Verify an inverse certificate for the harmonic polynomial in the monic
cyclotomic quotient. A failed composite-modulus inverse search is inconclusive.
The default exercises small exact controls, not the giant pinned modulus.
"""
import argparse
from hashlib import sha256
from math import gcd, isqrt
from pathlib import Path
from random import Random
from struct import Struct
from time import perf_counter

from flint import fmpz_mod_poly_ctx

RAW = Struct(">i")
FOLD_SHA = "bc2f0c42428f149720265ba0fcafda7baf74940fe9f88a30b290de66b44298f0"
U_SHA = "e807662be4d29369206517025e56f4ee098871c9d734cac8d26bfbde6aae0ab3"


def digest(path):
    s = sha256()
    with Path(path).open("rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            s.update(block)
    return s.hexdigest()


def read_raw(f):
    header = f.read(4)
    if len(header) != 4:
        raise ValueError("truncated coefficient length")
    (n,) = RAW.unpack(header)
    if abs(n) > 100_000_000:
        raise ValueError("oversized coefficient")
    data = f.read(abs(n))
    if len(data) != abs(n):
        raise ValueError("truncated coefficient payload")
    return int.from_bytes(data, "big") * (-1 if n < 0 else 1)


def put_raw(f, x):
    if x < 0:
        raise ValueError("expected a canonical nonnegative residue")
    data = x.to_bytes((x.bit_length() + 7) // 8, "big")
    f.write(RAW.pack(len(data)))
    f.write(data)


def fold_residues(path, m):
    with Path(path).open("rb") as f:
        if f.readline() != b"YAMARAM 26040609 243\n":
            raise ValueError("wrong fold header")
        a = [read_raw(f) % m for _ in range(243)]
        if f.read(1):
            raise ValueError("unexpected fold suffix")
    return a


def cyclotomic():
    a = [0] * 163
    a[0] = a[81] = a[162] = 1
    return a


def compress(a, m):
    return [(a[i] - a[162+i % 81]) % m for i in range(162)]


def verify_without_poly_backend(a, inv, f, m):
    """Schoolbook convolution / monic reduction on small controls only."""
    d = len(f)-1
    assert d > 0 and f[-1] == 1
    c = [0] * max(d, len(a)+len(inv)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(inv):
            c[i+j] = (c[i+j]+x*y) % m
    for k in range(len(c)-1, d-1, -1):
        for j in range(d):
            c[k-d+j] = (c[k-d+j]-c[k]*f[j]) % m
    return c[:d] == [1]+[0]*(d-1)


def unit_test(a, f, m, independent=False):
    # Status "unknown" does not mean that the resultant has a common factor
    # with m. A composite-modulus Euclidean pivot can fail even for units.
    R = fmpz_mod_poly_ctx(m)
    F, A = R(f), R(a)
    try:
        g, v, w = A.xgcd(F)
    except (ValueError, ZeroDivisionError):
        return None
    if g != R(1):
        return None
    if A*v+F*w != R(1) or A.mul_mod(v,F) != R(1):
        raise ArithmeticError("failed native monic inverse verification")
    answer = [int(x) for x in v.coeffs()]
    if independent and not verify_without_poly_backend(a, answer, f, m):
        raise ArithmeticError("failed independent inverse verification")
    return answer


def direct(a, p, d=243):
    assert (p-1) % d == 0 and all(p % k for k in range(2, isqrt(p)+1))
    r = next(y for x in range(2, p)
             if pow((y := pow(x, (p-1)//d, p)), d//3, p) != 1)
    out = 1
    for j in range(1,d):
        if j % 3 == 0:
            continue
        y, accum = pow(r, j, p), 0
        for c in reversed(a):
            accum = (accum*y+c) % p
        out = out*accum % p
    return out


def controls(path):
    composite = 35
    f = [1, 0, 1]
    # FLINT's Euclidean routine may decline here. The known certificate
    # is 31*(1-5*x), since (1-5*x)*(1+5*x) = 26 mod x^2+1.
    known = [31, (-155) % composite]
    assert verify_without_poly_backend([1,5],known,f,composite)
    m = unit_test([1,5],f,composite,True)
    print("unit with nonunit input lead:", "found" if m is not None else "backend inconclusive; hand inverse PASS")
    assert unit_test([2,1],f,composite,True) is None
    assert gcd(5,composite) == 5  # resultant of x^2+1 and x+2 is 5
    assert unit_test([2],f,composite,True)==[18]
    # x+2 is monic linear, so this exact resultant is f(-2)=5.
    assert sum(a*(-2)**i for i,a in enumerate(f)) == 5
    # A backend returning a polynomial is not an inverse certificate.
    # In python-flint 0.9.0 this raw API call returns 1, which does not verify.
    R7=fmpz_mod_poly_ctx(7)
    F7,G7=R7([1,1,1]),R7([2,6])
    assert (2*2+2+1)%7==0 and (6*2+2)%7==0
    try:
        raw=G7.inverse_mod(F7)
        assert G7.mul_mod(raw,F7)!=R7(1)
        print("unverified inverse_mod return rejected on the known F_7 nonunit")
    except (ValueError, ZeroDivisionError):
        print("backend reports known F_7 nonunit")
    assert unit_test([2,6],[1,1,1],7,True) is None
    count=0
    if path:
        for p in (26047171,26049601,26053003):
            a = fold_residues(path,p)
            b = compress(a,p)
            z = unit_test(b,cyclotomic(),p,True)
            assert (z is not None) == (direct(a,p) != 0)
            count+=1
    rng=Random(243)
    for d in (3,9,27,81,243):
        p=d+1
        while p<3 or not all(p % k for k in range(2,isqrt(p)+1)):
            p+=d
        h=d//3
        G=[0]*(2*h+1)
        G[0]=G[h]=G[2*h]=1
        for _ in range(12):
            a=[rng.randrange(-3*p,3*p) for _ in range(d)]
            b=[(a[i]-a[2*h+i%h])%p for i in range(2*h)]
            z=unit_test(b,G,p,True)
            assert (z is not None) == (direct(a,p,d)!=0)
            count+=1
    print(f"{count} direct primitive-root tests matched; all returned inverses checked by schoolbook arithmetic")


def benchmark(bits, d):
    # A large prime power gives a composite modulus and makes a random
    # nonunit pivot unlikely. The integer size, not a primality claim,
    # is what is being timed.
    m=(2**127-1)**(bits//127)
    R=fmpz_mod_poly_ctx(m)
    x=R.gen()
    F=x**d-13 if d==81 else x**162+x**81+1
    a=R([Random(i+984).getrandbits(m.bit_length())%m for i in range(d)])
    t0=perf_counter()
    v=a.inverse_mod(F)
    t1=perf_counter()
    assert a.mul_mod(v,F)==1
    print(f"degree={d} bits={m.bit_length()} inverse={t1-t0:.3f}s check={perf_counter()-t1:.3f}s")


def main():
    p=argparse.ArgumentParser(description=__doc__)
    sub=p.add_subparsers(dest="mode", required=True)
    c=sub.add_parser("control")
    c.add_argument("--fold")
    b=sub.add_parser("benchmark")
    b.add_argument("bits",type=int,choices=(30000,100000,300000))
    b.add_argument("degree",type=int,choices=(81,162))
    args=p.parse_args()
    if args.mode=="control":
        controls(args.fold)
    else:
        benchmark(args.bits,args.degree)


if __name__=="__main__":
    main()
