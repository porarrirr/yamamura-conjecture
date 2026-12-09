#!/usr/bin/env python3
"""Independently replay the serialized data without SymPy or Lean."""
import math
import re
from pathlib import Path

ROOT = Path("Yamamura/Research")


def jacobi(a, n):
    assert n > 0 and n % 2
    s = 1
    a %= n
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                s = -s
        a, n = n, a
        if a % 4 == n % 4 == 3:
            s = -s
        a %= n
    return s if n == 1 else 0


def read_tree(line):
    tokens = iter(re.findall(r"\.small|\.step|\d+|[][(),]", line))
    def expect(c):
        assert next(tokens) == c
    def parse():
        tag = next(tokens)
        p = int(next(tokens))
        if tag == ".small":
            assert 2 <= p <= 257 and all(p % r for r in range(2, math.isqrt(p)+1))
            return p
        assert tag == ".step"
        a = int(next(tokens))
        expect("[")
        product = 1
        while True:
            expect("(")
            q = parse()
            expect(",")
            e = int(next(tokens))
            assert e > 0
            expect(")")
            product *= q**e
            assert pow(a, (p-1)//q, p) != 1
            sep = next(tokens)
            if sep == "]":
                break
            assert sep == ","
        assert product == p-1 and pow(a, p-1, p) == 1
        return p
    return parse()


if __name__ == "__main__":
    for k in range(26, 32):
        lo = (math.isqrt(3*2**(k-1)-1)+1)|1
        hi = math.isqrt(7*2**(k-2)-1)
        hs = list(range(lo,hi+1,2))
        chunks = sorted(ROOT.glob(f"AdaptiveBandTwoWindow{k}Part*.lean"),
                        key=lambda f: int(f.stem.split("Part")[1]))
        ps = [read_tree(line) for f in chunks for line in f.read_text().splitlines()
              if line.lstrip().startswith(".step ")]
        assert len(hs) == len(ps)
        for s,p in zip(hs,ps):
            n=s*s
            assert 6*2**k <= 4*n < 7*2**k and 2*p < n < 3*p
            assert jacobi(3*(pow(2,n,p)+1),p) == -1
        print(k,len(hs),hs[0],hs[-1],max(ps))
