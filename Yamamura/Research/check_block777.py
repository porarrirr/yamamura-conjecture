"""Independently replay the degree lifts in OddSquareBlock777.lean with Python 3.12."""

import ast
from math import isqrt
from pathlib import Path
import re


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def is_prime(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n) + 1))


def jacobi(a, n):
    """Quadratic reciprocity, including the zero case."""
    a %= n
    sign = 1
    while a:
        while a % 2 == 0:
            if n % 8 in (3, 5):
                sign = -sign
            a //= 2
        if a % 4 == n % 4 == 3:
            sign = -sign
        a, n = n % a, a
    return sign if n == 1 else 0


def roots(lo, hi):
    first = (isqrt(lo - 1) + 1) | 1
    return (isqrt(hi - 1) - first) // 2 + 1


def main():
    lo, hi = 3 << 777, 7 << 776
    src = Path(__file__).with_name("OddSquareBlock777.lean").read_text(encoding="utf-8")
    chunks = re.findall(
        r"private def data(\d+) : List Step := (\[.*?\])\n\nprivate theorem checked", src, re.S
    )
    modulus, survivors, primes = 8, [1], set()
    stages = lifts = rejected_square = rejected_sign = 0
    width = 1
    for i, (k, data) in enumerate(chunks):
        require(int(k) == i, k)
        for r, rows, out in ast.literal_eval(data):
            stages += 1
            require(is_prime(r), (stages, r))
            new = modulus * r
            for p, e in rows:
                require(is_prime(p) and 5 <= p and e > 0, (stages, p, e))
                require(2 * p**e <= lo and hi <= 3 * p**e, (stages, p, e))
                require(pow(2, new, p) == 1, (stages, p, new))
                primes.add(p)
            squares = {j * j % r for j in range(r)}
            keep = []
            for a in survivors:
                for j in range(r):
                    b = a + modulus * j
                    lifts += 1
                    if b % r not in squares:
                        rejected_square += 1
                    elif any(jacobi(3 * (1 + pow(2, b, p)), p) == -1 for p, _ in rows):
                        rejected_sign += 1
                    else:
                        keep.append(b)
            require(out == keep, (stages, out, keep))
            width = max(width, len(keep))
            modulus, survivors = new, keep
        require(survivors == [1], i)
    require(hi <= modulus and survivors == [1], "incomplete certificate")
    print(f"chunks={len(chunks)} stages={stages} primes={len(primes)} max_p={max(primes)}")
    print(f"{lifts=} {rejected_square=} {rejected_sign=} max_survivors={width}")
    print(f"bits={modulus.bit_length()} {modulus=} {survivors=}")
    print(f"odd roots in third quarter = {roots(lo, hi)}")
    print(f"odd roots in dyadic interval = {roots(1 << 778, 1 << 779)}")


if __name__ == "__main__":
    main()
