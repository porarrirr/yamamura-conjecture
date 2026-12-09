#!/usr/bin/env python3
"""Generate exact second-band candidates for all odd roots in six hard dyadic windows.

Candidate search uses SymPy; Lean verifies every Lucas factor and Euler residue.
Run from the repository root. Writes only data-oriented proof shards.
"""
from functools import lru_cache
from math import isqrt
from pathlib import Path
from sympy import factorint, nextprime, jacobi_symbol

ROOT = Path("Yamamura/Research")
SIZE = 32
K_MIN, K_MAX = 26, 31


@lru_cache(None)
def cert(p):
    if p <= 257:
        return f".small {p}"
    fs = sorted((int(q), int(e)) for q, e in factorint(p-1).items())
    a = 2
    while pow(a, p-1, p) != 1 or any(pow(a, (p-1)//q, p) == 1 for q, _ in fs):
        a += 1
        if a == p:
            raise ValueError(f"{p} is not prime")
    return f".step {p} {a} [" + ", ".join(f"({cert(q)}, {e})" for q, e in fs) + "]"


def window(k):
    # For k >= 2 the endpoints below are integers.
    lo = isqrt(3 * 2**(k-1) - 1) + 1
    hi = isqrt(7 * 2**(k-2) - 1)
    return lo | 1, hi


def witness(s):
    n = s*s
    p = int(nextprime(n//3))
    trials = 0
    while 2*p < n:
        trials += 1
        a = 3*n*(pow(2,n,p)+1) % p
        if pow(a,p//2,p) == p-1:
            assert jacobi_symbol(a,p) == -1
            return p, trials
        p = int(nextprime(p))
    raise ValueError(f"no second-band witness for {s}")


def run(k):
    lo, hi = window(k)
    ns = list(range(lo,hi+1,2))
    data = [witness(s) for s in ns]
    print(k, lo, ns[-1], len(ns), max(p for p, _ in data),
          sum(c for _, c in data), max(c for _, c in data), flush=True)
    header = [
        "module",
        "public import Yamamura.Research.AdaptiveBandTwoCore",
        "@[expose] public section",
        "namespace Yamamura.Research.AdaptiveBandTwoCore",
        "set_option maxRecDepth 6000",
        "set_option maxHeartbeats 0",
        "",
    ]
    group = 4 * SIZE
    modules, groups = [], []
    for first in range(0,len(ns),group):
        head = header[:]
        blocks = []
        for offset in range(first,min(first+group,len(ns)),SIZE):
            chunk = data[offset:offset+SIZE]
            l = lo + 2*offset
            r = l + 2*len(chunk)
            j = f"{k}_{offset//SIZE}"
            head += [f"private def data{j} : List PrimeTree := ["]
            head += ["  "+cert(p)+("," if i+1<len(chunk) else "") for i,(p,_) in enumerate(chunk)]
            head += [
                "]",
                f"private theorem block{j} : Witnesses {l} {r} := by",
                f"  exact certifyTable {l} {r} data{j} (by decide) (by decide) (by decide +kernel)",
                "",
            ]
            blocks.append(f"block{j}")
        name = f"window{k}part{first//group}"
        expr = blocks[0]
        for part in blocks[1:]:
            expr = f"(combine {expr} {part})"
        l = lo + 2*first
        r = lo + 2*min(first+group,len(ns))
        head += [
            f"theorem {name} : Witnesses {l} {r} := {expr}",
            "end Yamamura.Research.AdaptiveBandTwoCore",
            "",
        ]
        mod = f"AdaptiveBandTwoWindow{k}Part{first//group}"
        (ROOT/(mod+".lean")).write_text("\n".join(head),encoding="utf-8")
        modules.append(mod)
        groups.append(name)
    end = lo + 2*len(ns)
    expr = groups[0]
    for group in groups[1:]:
        expr = f"(combine {expr} {group})"
    head = ["module"] + [f"public import Yamamura.Research.{m}" for m in modules] + [
        "@[expose] public section",
        "namespace Yamamura.Research.AdaptiveBandTwoCore",
        f"theorem window{k} : Witnesses {lo} {end} := {expr}",
        "end Yamamura.Research.AdaptiveBandTwoCore",
        "",
    ]
    (ROOT/f"AdaptiveBandTwoWindow{k}.lean").write_text("\n".join(head),encoding="utf-8")


if __name__ == "__main__":
    for k in range(K_MIN,K_MAX+1):
        run(k)
