"""Independent arithmetic check of the packed inputs. Lean checks the theorems."""

from math import isqrt
from pathlib import Path
import re


def jacobi(x, y):
    sign = 1
    while x:
        while x % 2 == 0:
            x //= 2
            if y % 8 in (3, 5):
                sign = -sign
        if x % 4 == y % 4 == 3:
            sign = -sign
        x, y = y % x, x
    return sign if y == 1 else 0


def main():
    rows = {}
    for path in Path(__file__).parent.glob("OddSquareWindows*.lean"):
        for root, size, code in re.findall(r"  block (\d+) (\d+)\s+(0x[0-9a-f]+)", path.read_text()):
            word = int(code, 16)
            for i in reversed(range(int(size))):
                word, entry = divmod(word, 2**18)
                p, e = divmod(entry, 16)
                m = int(root) + 2*i
                if m in rows or not 5 <= p <= 10000 or any(p % d == 0 for d in range(2, isqrt(p)+1)):
                    raise ValueError(f"Duplicate root or invalid prime at {m}")
                if e == 0 or not 2*p**e < m*m < 3*p**e or jacobi(3*(pow(2, m*m, p)+1), p) != -1:
                    raise ValueError(f"Invalid certificate at {m}")
                rows[m] = p
            if word:
                raise ValueError(f"Unused bits in block {root}")
    expected = {m for m in range(7, 1284239, 2) if bin(m*m).startswith("0b110")}
    if rows.keys() != expected:
        raise ValueError(f"Wrong coverage, first difference at {min(rows.keys() ^ expected)}")
    print(f"{len(rows)} roots, {len(set(rows.values()))} primes, maximum prime {max(rows.values())}")
    print(f"{sum(m % p == 0 for m, p in rows.items())} witnesses with p dividing m")


if __name__ == "__main__":
    main()
