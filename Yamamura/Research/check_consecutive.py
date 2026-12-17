"""Replay every certificate without the search, a sieve or Euler's criterion."""

import ast
from collections import Counter
from functools import cache
from math import isqrt
from pathlib import Path
import re


@cache
def prime(p):
    return p >= 2 and all(p % a for a in range(2, isqrt(p) + 1))


def jacobi(a, p):
    value = 1
    while a % p:
        a %= p
        while a % 2 == 0:
            a //= 2
            if p % 8 in (3, 5):
                value = -value
        if p % 4 == a % 4 == 3:
            value = -value
        a, p = p, a
    return value if p == 1 else 0


def odd_roots(lo, hi):
    first = (isqrt(lo - 1) + 1) | 1
    return (isqrt(hi - 1) - first) // 2 + 1


def require(ok, *details):
    if not ok:
        raise ValueError(details)


def main():
    windows = {}
    for path in Path(__file__).parent.glob("OddSquareConsecutive[0-9]*.lean"):
        for k, data in re.findall(r"window (\d+) (\[.*?\]) \(by(?:\n| decide \+kernel\))",
                                  path.read_text(encoding="utf-8"), re.S):
            require(int(k) not in windows, k, "repeated interval")
            windows[int(k)] = ast.literal_eval(data)
    require(sorted(windows) == list(range(38, 126)), sorted(windows))
    counts, primes = Counter(), set()
    for k, steps in sorted(windows.items()):
        lo, hi = 6 << k, 7 << k
        counts["odd_roots"] += odd_roots(lo, hi)
        modulus, survivors = 8, [1]
        for r, rows, out in steps:
            counts["stages"] += 1
            require(prime(r), k, r)
            new = modulus * r
            for p, e in rows:
                require(prime(p) and 5 <= p and e > 0, k, p, e)
                require(2 * p**e <= lo and hi <= 3 * p**e, k, p, e)
                require(pow(2, new, p) == 1, k, p, new)
                primes.add(p)
                counts["tests"] += 1
            squares = {a*a % r for a in range(r)}
            keep = []
            for a in survivors:
                for b in range(a, new, modulus):
                    counts["lifts"] += 1
                    if b % r not in squares:
                        counts["nonsquare"] += 1
                    elif any(jacobi(3 * (1 + pow(2, b, p)), p) < 0 for p, _ in rows):
                        counts["negative"] += 1
                    else:
                        keep.append(b)
            require(keep == out, k, new, keep, out)
            modulus, survivors = new, keep
            counts["max_list"] = max(counts["max_list"], len(keep))
        require(modulus >= hi and all(a < lo or hi <= a for a in survivors), k, survivors)
        counts["non_singleton"] += len(survivors) > 1
    print(f"windows={len(windows)} primes={len(primes)} max_p={max(primes)}")
    print(" ".join(f"{key}={value}" for key, value in sorted(counts.items())))
    print(f"first excluded root bound = {isqrt((6 << 126) - 1) + 1}")


if __name__ == "__main__":
    main()
