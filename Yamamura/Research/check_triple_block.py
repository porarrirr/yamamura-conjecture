"""Exact second-band signs for every nontrivial conductor at one degree."""

from math import isqrt
from sympy import nextprime


def main():
    m = 3**11 * 5**6
    n = m*m
    assert n < 2**64 and n >> (n.bit_length() - 3) == 6
    pairs = [(i, j) for i in range(23) for j in range(13)]
    labels = [3**i * 5**j for i, j in pairs]
    pivots = {}
    negative = []
    p = n // 3
    for row in range(1, 601):
        p = int(nextprime(p))
        assert 2*p <= n < 3*p and p > isqrt(n)
        residues = [(pow(2, t, p) + 1) % p for t in labels]
        # Exclude the whole row if any numerator or denominator vanishes.
        if not all(residues):
            continue
        signs = [pow(z, (p-1)//2, p) == p-1 for z in residues]
        if signs[0] != signs[-1]:
            negative.append(p)
        bits = 0
        for index, (i, j) in enumerate(pairs[1:], start=1):
            sign = signs[index]
            if i:
                sign ^= signs[index - 13]
            if j:
                sign ^= signs[index - 1]
            if i and j:
                sign ^= signs[index - 14]
            bits |= sign << (index - 1)
        assert bits.bit_count() % 2 == (signs[0] ^ signs[-1])
        while bits:
            pivot = bits.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = bits
                break
            bits ^= pivots[pivot]
        if len(pivots) == len(labels) - 1:
            break
    assert len(pivots) == 298 and negative
    print("root", m, "degree", n, "rank", len(pivots), "rows", row,
          "last prime", p, "negative", len(negative), "first", negative[0])


if __name__ == "__main__":
    main()
