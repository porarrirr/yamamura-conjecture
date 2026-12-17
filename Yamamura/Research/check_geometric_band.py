"""Reconstruct the Lean table and check one prime member using integer arithmetic."""

from math import gcd, isqrt
from pathlib import Path
import re


SOURCE = Path(__file__).with_name("GeometricTernary.lean")
MODULUS = 420814761645953691114234646315120154948925315393220246070261195675490939733998304000


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def table():
    text = SOURCE.read_text(encoding="utf-8")
    assert int(text.split("def modulus : ℕ :=")[1].split()[0]) == MODULUS
    assert gcd(3, MODULUS) == 1 and MODULUS % 2 == 0
    rows = re.findall(r"\bchunk (\d+) (\d+)\s+(\d+)\s+\(by decide \+kernel\)", text)
    ps = [p for p in range(5, 10001) if MODULUS % (p-1) == 0 and prime(p)]
    powers = {p: (1, p) for p in ps}
    expected = 3
    used = set()
    q3 = all_q3 = 0
    for start, size, word in rows:
        assert int(start) == expected
        packed = 0
        for t in range(expected, expected + int(size)):
            lo, hi = 9**t, 10*9**(t-1)
            h = lo.bit_length() - 3
            if 6 << h <= lo < 7 << h:
                q3 += 1
                all_q3 += int(hi <= 7 << h)
            for p in ps:
                e, v = powers[p]
                while 2*v*p <= lo:
                    e, v = e+1, v*p
                powers[p] = e, v
                if 2*v <= lo and hi <= 3*v and pow(3*(pow(2, lo, p)+1), p//2, p) == p-1:
                    assert 0 < e < 8192 and p**e == v
                    packed = (packed << 27) + (p << 13) + e
                    used.add(p)
                    break
            else:
                raise AssertionError(("missing", t))
        assert packed == int(word)
        expected += int(size)
    assert expected == 4097
    print("chunks, exponents, distinct witnesses, largest witness",
          len(rows), expected-3, len(used), max(used))
    print("central roots in Q3, whole windows in Q3", q3, all_q3)


def prime_member():
    # First choose q in the progression, with 2^966 dividing q-1.
    # The single modular power below proves primality (see the note).
    t = 1216
    a = 3**t
    v = 1 << 966
    d = gcd(v, MODULUS)
    rest = MODULUS // d
    assert (a-1) % d == 0
    start = (a-1)//d * pow(v//d, -1, rest) % rest
    k = start + ((a//v - start + rest - 1)//rest + 1166) * rest
    q = k*v+1
    assert 0 < k < v and pow(3, (q-1)//2, q) == q-1
    assert q % MODULUS == a % MODULUS and a*a <= q*q < 10 * 9**(t-1)
    assert 6 << 3852 <= a*a < q*q < 7 << 3852
    print("t, prime bits, degree bits", t, q.bit_length(), (q*q).bit_length())


if __name__ == "__main__":
    table()
    prime_member()
