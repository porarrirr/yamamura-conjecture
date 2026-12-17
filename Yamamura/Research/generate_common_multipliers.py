"""Recreate the three kernel-checked tables of second-band witnesses."""
from math import isqrt

LOW = 5 << 2046
HIGH = 101 * LOW // 100
MODULUS = 946616393923200


def primes():
    for p in range(5, 5001, 2):
        if MODULUS % (p-1) == 0 and all(p % i for i in range(2, isqrt(p)+1)):
            yield p


def table(j):
    missing = set(range(1, 1002, 2))
    found = {}
    lower, upper = LOW**(2*j), HIGH**(2*j)
    for p in primes():
        # Start below lower / 2 using a rational upper bound for log2 p.
        e = 128 * (lower.bit_length()-3) // (p**128).bit_length()
        power = p**e
        while 2 * power <= 1001**2 * lower:
            lo = isqrt((2*power-1) // lower) + 1
            hi = isqrt((3*power-1) // upper)
            for u in range(lo | 1, min(hi, 1001) + 1, 2):
                if u not in missing:
                    continue
                a = 3 * (pow(2, (u * 1009**j)**2, p) + 1)
                if pow(a, p//2, p) == p-1:
                    assert 0 < e < 10000
                    found[u] = 10000*p + e
                    missing.remove(u)
            e += 1
            power *= p
    assert not missing
    return sum(c * 10**(8*((u-1)//2)) for u, c in found.items())


if __name__ == '__main__':
    for j in (1, 2, 3):
        print(f'private def data{j} : ℕ := {table(j)}')
