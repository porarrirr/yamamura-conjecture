#!/usr/bin/env python3
"""Exact interval sweep for the certified band-two detector rows.

Counts odd square roots, rather than inspecting enormous discriminants.
The optional eighth through fifteenth rows are the divisor-conditioned
Euler rows in BandTwoProbeTable; the first seven are in BandTwoMovingProbes.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from math import isqrt, lcm

CORE = [(p, 3) for p in [13, 37, 97, 109, 241, 433, 1009]]
EXTRA = [(41, 5), (89, 11), (113, 7), (137, 17), (157, 13),
         (229, 19), (277, 23), (233, 29)]

def odd_multiples(a, b, d=1):
    # d is always odd.
    return (b // d + 1) // 2 - (((a - 1) // d + 1) // 2)

def inclusion_exclusion(ds):
    # Coalesce equal lcms when several active probe conditions overlap.
    counts = Counter()
    for d in sorted(set(ds)):
        new = Counter(counts)
        new[d] += 1
        for k, c in counts.items():
            new[lcm(k, d)] -= c
        counts = Counter({k: c for k, c in new.items() if c})
    return counts

def q3_intervals(N):
    for k in range((N * N).bit_length()):
        B = 1 << k
        lo = isqrt((6 * B) // 4) + 1
        hi = isqrt((7 * B - 1) // 4)
        if lo <= hi and lo <= N:
            yield lo, min(hi, N)

def probe_intervals(N, p):
    P = p
    while 2 * P <= N * N:
        lo = isqrt(2 * P - 1) + 1
        hi = isqrt(3 * P - 1)
        if lo <= hi and lo <= N:
            yield lo, min(hi, N)
        P *= p

def sweep(N, rows):
    changes = defaultdict(list)
    def insert(i, a, b):
        changes[a].append((i, 1))
        changes[b + 1].append((i, -1))
    for a, b in q3_intervals(N):
        insert(-1, a, b)
    for i, (p, _) in enumerate(rows):
        for a, b in probe_intervals(N, p):
            insert(i, a, b)
    active = Counter()
    last = 1
    total = certified = ramified = 0
    for x in sorted(changes):
        if x > last and active[-1]:
            total += odd_multiples(last, x - 1)
            now = [rows[i] for i in active if i >= 0 and active[i]]
            for k, c in inclusion_exclusion(d for _, d in now).items():
                certified += c * odd_multiples(last, x - 1, k)
            for k, c in inclusion_exclusion(p * d for p, d in now).items():
                ramified += c * odd_multiples(last, x - 1, k)
        for i, v in changes[x]:
            active[i] += v
        last = x
    assert 0 <= ramified <= certified <= total
    return total, certified, ramified

def brute(N, rows):
    total = certified = ramified = 0
    for s in range(1, N + 1, 2):
        n = s*s
        B = 1 << (n.bit_length() - 1)
        if not 6*B < 4*n < 7*B:
            continue
        total += 1
        hits = []
        for p,d in rows:
            if s % d:
                continue
            P = p
            while P*p <= n:
                P *= p
            if 2*P <= n < 3*P:
                hits.append(p)
        certified += bool(hits)
        ramified += any(s % p == 0 for p in hits)
    return total, certified, ramified

def main():
    parser = ArgumentParser()
    parser.add_argument("--max-root", type=int, default=(1 << 32) - 1)
    parser.add_argument("--core-only", action="store_true")
    args = parser.parse_args()
    assert args.max_root > 0
    rows = CORE if args.core_only else CORE + EXTRA
    for c in [100, 1234, 11037, 41013]:
        assert sweep(c, rows) == brute(c, rows), (c, rows)
    z = sweep(args.max_root, rows)
    print(f"root bound {args.max_root}; {len(rows)} probes")
    print(f"strict-Q3 roots {z[0]}; certified union {z[1]}; ramified-probe subunion {z[2]}")
    if z[0]:
        print(f"certified fraction {100*z[1]/z[0]:.8f}%")
if __name__ == "__main__":
    main()
