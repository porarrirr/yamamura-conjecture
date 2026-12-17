"""Exact finite test for the sign matrix in translated-square-blocks.md.

Find independent tests at *one* prescribed scale. No sieving heuristics,
floating-point arithmetic, probable primes or polynomial evaluation.
"""

from hashlib import sha256
from math import isqrt, lcm


def require(ok):
    if not ok:
        raise ArithmeticError("failed certificate check")


def primes(lo, hi):
    """Segmented Eratosthenes, both endpoints inclusive, lo >= 2."""
    candidates = bytearray([1]) * (hi - lo + 1)
    for d in range(2, isqrt(hi) + 1):
        start = max(d * d, (lo + d - 1) // d * d)
        if start <= hi:
            candidates[start - lo :: d] = bytes(1 + (hi - start) // d)
    return [lo + j for j, ok in enumerate(candidates) if ok]


def floor_root(x, e):
    lo, hi = 0, 1 << ((x.bit_length() + e - 1) // e)
    while hi - lo > 1:
        b = (lo + hi) // 2
        if b**e <= x:
            lo = b
        else:
            hi = b
    require(lo**e <= x < (lo + 1) ** e)
    return lo


def row(p, offsets, small):
    bits = 0
    for d in small + [3 * (pow(2, b * b, p) + 1) for b in offsets]:
        symbol = pow(d, (p - 1) // 2, p)
        if symbol == 0:
            return None
        require(symbol in (1, p - 1))
        bits = 2 * bits + int(symbol == p - 1)
    return bits


def insert(basis, bits):
    while bits:
        i = bits.bit_length() - 1
        if i not in basis:
            basis[i] = bits
            return True
        bits ^= basis[i]
    return False


def check():
    t, k, e = 100, 16384, 560
    m = 2**k
    offsets = list(range(2 * t + 1, 4 * t, 2))
    small = primes(2, 541)
    require(len(small) == len(offsets) == t)
    lo = floor_root(5 * m // 2, e) + 1
    hi = floor_root(29 * m // 10, e)
    basis, chosen, rows = {}, [], []
    tested = 0
    for p in primes(lo, hi):
        tested += 1
        bits = row(p, offsets, small)
        if bits is not None and insert(basis, bits):
            chosen.append(p)
            rows.append(bits)
            if len(chosen) == 2 * t:
                break
    require(len(basis) == 2 * t)
    period = lcm(*offsets, *(p - 1 for p in chosen))
    lower, upper = isqrt(13 * m // 2) + 1, isqrt(7 * m - 1)
    first = -(-lower // period) * period
    last = (upper - max(offsets)) // period * period
    require(first <= last and period > 4 * t and period % 2 == 0)
    require(all(period % b == 0 and first > b for b in offsets))
    require(6 * m <= first**2 and (last + max(offsets)) ** 2 < 7 * m)
    for p, bits in zip(chosen, rows, strict=True):
        require(period % (p - 1) == 0)
        require(2 * p**e <= first**2 and (last + max(offsets)) ** 2 < 3 * p**e)
        # Check both endpoints. For the other centers, the exponents
        # modulo p-1 agree by the divisibility just checked.
        for center in (first, last):
            residues = [(center + b) % (p - 1) for b in offsets]
            require(row(p, residues, small) == bits)
    count = (last - first) // period + 1
    print(f"t={t} k={k} e={e} small<={small[-1]} range=[{lo},{hi}]")
    print(f"tested={tested} rank={len(basis)} period_bits={period.bit_length()}")
    print(f"number_of_blocks >= 2^{count.bit_length() - 1}")
    print("sha256(comma-separated primes) =", sha256(",".join(map(str, chosen)).encode()).hexdigest())


if __name__ == "__main__":
    check()
