#!/usr/bin/env python3
"""Verify only the mod-3 character-relevant split progressions in a tail."""
import argparse
from math import lcm, prod
from pathlib import Path
from struct import iter_unpack
from subprocess import PIPE, Popen
from time import monotonic

from flint import fmpz, fmpz_poly
from check_split_progression_strip import harmonic_mod, upper_dft_roots

Q, BASE, LIMIT = 83, 10**9, 10**10


def candidate_blocks(sieve,d,only_mod_three):
    with Popen([str(sieve),str(d),str(LIMIT)],stdout=PIPE) as process:
        while raw:=process.stdout.read(32768*8):
            block=[p for (p,) in iter_unpack("<Q",raw) if p>BASE and (not only_mod_three or p%3==2)]
            assert all(p<=LIMIT and p%d==1 for p in block)
            if block:
                yield block
        assert process.wait()==0


def low_tail(sieve):
    n=Q**2
    L=fmpz(lcm(*range(1,n+1)))
    C=[fmpz(0)]*Q
    C[0]=L
    for i in range(1,n+1):
        C[i%Q]+=L//i
    A=fmpz_poly([1]*Q).resultant(fmpz_poly(C))
    count=0
    for block in candidate_blocks(sieve,Q,False):
        pool=fmpz(prod(block))
        assert A.gcd(pool)==1
        count+=len(block)
    assert count==4929044
    print("lower tail: no roots in",count,"split primes",flush=True)


def upper_tail(sieve):
    n=Q**2
    count=0
    for block in candidate_blocks(sieve,n,True):
        for p in block:
            assert not upper_dft_roots(Q,p,harmonic_mod(n,p)),p
            count+=1
    assert count==29710
    print("upper tail: no roots in",count,"character-relevant split primes",flush=True)


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--sieve",type=Path,required=True)
    ap.add_argument("--part",choices=("lower","upper","both"),default="both")
    args=ap.parse_args()
    start=monotonic()
    if args.part!="upper": low_tail(args.sieve)
    if args.part!="lower": upper_tail(args.sieve)
    print(f"tail check {monotonic()-start:.2f} seconds",flush=True)
