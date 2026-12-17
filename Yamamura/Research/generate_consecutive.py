"""Reproduce the 88 interval certificates using CPython 3.12, standard library only."""

import argparse
from collections import defaultdict
from functools import cache
from math import gcd, isqrt, lcm, log
from pathlib import Path
import textwrap


LIMIT = 7_800_000
BLOCKS = [(38, 57), (58, 69), (70, 80), (81, 96), (97, 110), (111, 125)]


@cache
def sieve():
    prime = bytearray([1]) * (LIMIT + 1)
    prime[:2] = bytes(2)
    for p in range(2, isqrt(LIMIT) + 1):
        if prime[p]:
            prime[p*p::p] = bytes(len(range(p*p, LIMIT + 1, p)))
    return prime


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


def available(k, radices):
    """Use periods whose prime factors are all allowed radices."""
    def smooth(d):
        for r in radices:
            while d % r == 0:
                d //= r
        return d == 1

    lo, hi = 6 << k, 7 << k
    rows = []
    prime = sieve()
    e = 1
    while 2 * 5**e <= lo:
        left = lower_bound((hi + 2) // 3, e, LIMIT)
        right = lower_bound(lo // 2 + 1, e, LIMIT)
        for p in range(left, right):
            if prime[p]:
                d = order(p)
                if smooth(d):
                    rows.append((p, e, d))
        e += 1
    return sorted(rows)


def settings(k):
    # Larger search budgets for two especially sparse intervals.
    if k == 68:
        return 113, 200, 3000
    if k == 92:
        return 83, 150, 1700
    if k <= 56:
        return 47, 20, 700
    if k <= 66:
        return 47, 20, 1200
    if k <= 89:
        return 71, 23, 1200
    return 101, 30, 1200


def search(k):
    limit, width, cap = settings(k)
    radices = [r for r in range(2, limit + 1) if sieve()[r]]
    rows = available(k, radices)
    period = lcm(*(d for _, _, d in rows))
    squares = {r: {i*i % r for i in range(r)} for r in radices}
    lo, hi = 6 << k, 7 << k

    @cache
    def cuts(p, b):
        return pow(3*(1 + pow(2, b, p)), p//2, p) == p-1

    def lift(t, survivors, r, tests):
        keep, used = [], set()
        count = 0
        for a in survivors:
            for j in range(r):
                b = a + t*j
                if b % r not in squares[r]:
                    continue
                for p, e, d in tests:
                    count += 1
                    if cuts(p, b % d):
                        used.add((p, e))
                        break
                else:
                    keep.append(b)
        return keep, count, sorted(used)

    best, answer = float("inf"), None
    # Keys are moduli. Each value stores the cost, actual survivors and path.
    frontier = {8: (0, [1], [])}
    for _ in range(29):
        new, scores = {}, {}
        for t, (cost, survivors, prev) in frontier.items():
            groups = defaultdict(list)
            for p, e, d in rows:
                r = d // gcd(t, d)
                if r in squares:
                    groups[r].append((p, e, d))
            for r in radices:
                u = t*r
                if period % (u // gcd(u, 8)) or r*len(survivors) > cap:
                    continue
                # Allow a small radix even when it unlocks no new sign yet.
                if not groups[r] and r > 13:
                    continue
                work = cost + r*len(survivors) + 6
                if work >= best or (u in new and new[u][0] <= work):
                    continue
                keep, count, used = lift(t, survivors, r, groups[r])
                work += 2*count + 4*len(used) + 0.5*len(keep)
                if work >= best or (u in new and new[u][0] <= work):
                    continue
                path = prev + [(r, used, keep)]
                if u >= hi and all(a < lo or hi <= a for a in keep):
                    best, answer = work, path
                    continue
                new[u] = (work, keep, path)
                scores[u] = (log(work+90) + 1.4*log(len(keep)+0.7) - 0.53*log(min(hi, u))
                             + (0.35*log(u/hi) if u > hi else 0))
        frontier = {u: new[u] for u in sorted(new, key=scores.get)[:width]}
        if not frontier:
            break
    if answer is None:
        raise RuntimeError(f"no certificate found at k={k}")
    return answer


def proof(steps):
    """Check at most 2000 lifts per piece unless one stage itself is larger."""
    lines = []
    before, count, first = 1, 0, 0
    for i, (r, _, out) in enumerate(steps):
        if count and count + r*before > 2000:
            lines.extend([f"    apply divide {i-first}", "    · decide +kernel"])
            count, first = 0, i
        count += r*before
        before = len(out)
    if not lines:
        return " (by decide +kernel)\n"
    return " (by\n" + "\n".join(lines) + "\n    decide +kernel)\n"


def render(lo, hi):
    # Each half of the range accumulates the previous interval theorems.
    # At most two of the large certificate modules need building together.
    start = 38 if lo < 81 else 81
    previous = BLOCKS[BLOCKS.index((lo, hi))-1][0] if lo != start else None
    dependency = f'import Yamamura.Research.OddSquareConsecutive{previous}\n' if previous else ''
    out = [f'''module

public import Yamamura.Research.OddSquareCriterion
import all Yamamura.Research.OddSquareIntervalLift
{dependency}import Mathlib.Tactic.IntervalCases

-- Generated by generate_consecutive.py. Each interval is checked independently.
namespace Yamamura.Research.OddSquare.Consecutive

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
''']
    for k in range(lo, hi+1):
        out.append(f'private theorem covered{k} : Covered {k} :=\n  window {k} [')
        steps = search(k)
        lines = [textwrap.fill(str(step), 104, initial_indent='    ', subsequent_indent='      ',
                               break_long_words=False, break_on_hyphens=False)
                 for step in steps]
        out.append(',\n'.join(lines) + ']' + proof(steps))
    name = 'private theorem current' if previous else f'public theorem through{hi}'
    out.append(f'''{name} {{k : ℕ}} (hl : {lo} ≤ k) (hu : k ≤ {hi}) :
    ∀ m : ℕ, m % 2 = 1 → 6 * 2^k ≤ m^2 → m^2 < 7 * 2^k → ∃ p, Detects m p := by
  interval_cases k''')
    out.extend(f'  · exact covered{k}' for k in range(lo, hi+1))
    if previous:
        out.append(f"""
public theorem through{hi} {{k : ℕ}} (hl : {start} ≤ k) (hu : k ≤ {hi}) :
    ∀ m : ℕ, m % 2 = 1 → 6 * 2^k ≤ m^2 → m^2 < 7 * 2^k → ∃ p, Detects m p := by
  by_cases h : k ≤ {lo-1}
  · exact through{lo-1} hl h
  exact current (by omega) hu""")
    out.append('\nend Yamamura.Research.OddSquare.Consecutive\n')
    return '\n'.join(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="replace the checked-in tables")
    args = parser.parse_args()
    for lo, hi in BLOCKS:
        target = Path(__file__).with_name(f"OddSquareConsecutive{lo}.lean")
        data = render(lo, hi)
        if args.write:
            target.write_text(data, encoding="utf-8")
        elif data != target.read_text(encoding="utf-8"):
            raise ValueError(f"certificate mismatch in {target.name}")
        print(f"{target.name} agrees for k={lo}..{hi}", flush=True)


if __name__ == "__main__":
    main()
