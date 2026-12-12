#!/usr/bin/env python3
"""Check both probes and replay the one-degree support screen from pinned #594."""
import importlib.util
import hashlib
from math import isqrt
from pathlib import Path
import sys

Q = 7307
N = Q*Q
MARKED = 20395839119
LOW = 102299
PIN = "6606d721569e4dfe048735e553a2a9f5de71c0aeffa21e1c4e67bf68e8a864ad"


def prime_trial(p):
    return p % 2 == 1 and all(p % d for d in range(3, isqrt(p)+1, 2))


def chi(a, p):
    t = pow(a % p, (p-1)//2, p)
    assert t in (1, p-1)
    return 1 if t == 1 else -1


def exact_probes():
    for p, u, v, row in ((22247143, 12972937, 5313375, (-1, 1)),
                        (22248091, 5910300, 12210305, (1, -1))):
        assert p % 4 == 3 and 2*p <= N < 3*p and p*p > N and prime_trial(p)
        t = p-2
        assert pow(t, Q, p) == u and pow(u, Q, p) == v
        a, b, c = (chi(x-1, p) for x in (t, u, v))
        assert (a*b, b*c) == row
        assert chi(LOW, p) == chi(MARKED, p) == 1
        print(p, row, "neutral at", LOW, MARKED)


def exact_support(path):
    assert hashlib.sha256(path.read_bytes()).hexdigest() == PIN
    spec = importlib.util.spec_from_file_location("pinned_block", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    q, checks, low, original = mod.run_one(Q)
    assert (q, checks, low) == (Q, [1639, 0], [[LOW], []])
    old = []
    for z, aux in original[:2]:
        mark = sum(chi(MARKED, p) < 0 for p in aux) % 2
        old.append(z ^ (2*mark))
    assert old == [3, 0]
    print("complete below-degree support screen", checks, low,
          "old residual rows", old)


if __name__ == "__main__":
    exact_probes()
    if len(sys.argv) != 2:
        raise SystemExit("Pass the exact #594 checker file for the below-degree replay.")
    exact_support(Path(sys.argv[1]))
