"""Reproduce the auxiliary search for OddSquareBlock777.lean with Python 3.12."""

import ast
from collections import defaultdict
from math import gcd, isqrt, log
from pathlib import Path
from random import Random
import re


def order(p):
    """Multiplicative order of 2 for an odd prime p."""
    d = rest = p - 1
    f = 2
    while f * f <= rest:
        if rest % f == 0:
            while rest % f == 0:
                rest //= f
            while d % f == 0 and pow(2, d // f, p) == 1:
                d //= f
        f += 1
    if rest > 1:
        while d % rest == 0 and pow(2, d // rest, p) == 1:
            d //= rest
    return d


def lower_bound(target, e, cap):
    # First integer x >= 5 such that x**e >= target, clipped at cap + 1.
    a, b = 5, cap + 1
    while a < b:
        mid = (a + b) // 2
        if mid**e >= target:
            b = mid
        else:
            a = mid + 1
    return a


def active(h, cap):
    prime = bytearray([1]) * (cap + 1)
    prime[:2] = bytes(2)
    for p in range(2, isqrt(cap) + 1):
        if prime[p]:
            prime[p*p::p] = bytes(len(range(p*p, cap + 1, p)))
    lo, hi = 3 << h, 7 << (h - 1)
    pool = []
    e = 1
    while 2 * 5**e <= lo:
        left = lower_bound((hi + 2) // 3, e, cap)
        right = lower_bound(lo // 2 + 1, e, cap)
        for p in range(left, right):
            if prime[p]:
                pool.append((p, e, order(p)))
        e += 1
    return prime, sorted(pool)


def choices(pool, prime, t, size):
    groups = defaultdict(list)
    for p, e, d in pool:
        r = d // gcd(d, t)
        if 1 < r <= 600 and prime[r]:
            groups[r].append((p, e, d))
    scores = []
    for r, rows in groups.items():
        use_square = t % r != 0 and r <= 300
        score = (0.5 if use_square else 1.0) * r * 0.55**len(rows)
        if score * size <= 600:
            scores.append((score, r, rows, use_square))
    return sorted(scores)[:6]


def search(h, pool, prime):
    rng = Random(0)
    t, survivors = 8, [1]
    while t < 7 << (h - 1):
        options = []
        for _, r, rows, use_square in choices(pool, prime, t, len(survivors)):
            squares = {j*j % r for j in range(r)}
            lifts = [a + t*j for a in survivors for j in range(r)
                     if not use_square or (a + t*j) % r in squares]
            if len(lifts) > 2000:
                continue
            tests = []
            for p, e, d in rows:
                keep = [a for a in lifts if pow(3 * (1 + pow(2, a % d, p)), p//2, p) != p-1]
                if len(keep) < len(lifts):
                    tests.append((p, e))
                    lifts = keep
                    if lifts == [1]:
                        break
            if tests:
                cost = log((len(lifts) - 0.8) / (len(survivors) - 0.8)) / log(r)
                options.append((cost + rng.random()/10, r, lifts, tests))
        if not options:
            raise ValueError(f"no step at {t=}")
        _, r, survivors, tests = min(options)
        yield r, tests
        t *= r
    if survivors != [1]:
        raise ValueError("nontrivial final residue")


def main():
    prime, pool = active(777, 12_000_000)
    found = list(search(777, pool, prime))
    src = Path(__file__).with_name("OddSquareBlock777.lean").read_text(encoding="utf-8")
    data = re.findall(r"private def data\d+ : List Step := (\[.*?\])\n\nprivate theorem", src, re.S)
    stored = [(r, rows) for chunk in data for r, rows, _ in ast.literal_eval(chunk)]
    if found != stored:
        raise ValueError("different radix or test selection")
    print(f"active={len(pool)} stages={len(found)} selected={sum(len(rows) for _, rows in found)}")


if __name__ == "__main__":
    main()
