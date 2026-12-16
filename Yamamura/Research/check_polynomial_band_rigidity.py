"""Local finite controls for the two-prime polynomial obstruction."""

from math import isqrt


def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p) + 1))


def check(r, s):
    p = 2 * r * s + 1
    assert prime(r) and prime(s) and prime(p) and s > r and r % 4 == 1
    assert pow(2, 2 * s, p) != 1 and pow(2, 2 * r, p) != 1
    rows = [0] * r
    for n in range(1, p - 1, 2):
        if pow(3 * (1 + pow(2, n * n, p)), (p - 1) // 2, p) in (0, 1):
            rows[n % r] |= 1 << (n % s)
    columns = [[x for x, row in enumerate(rows) if row >> z & 1]
               for z in range(s)]
    columns.sort(key=len, reverse=True)
    full = (1 << s) - 1
    tested = 0
    excluded = 0
    k = (r - 1) // 4
    for a in range(1, r):
        for b in range(r):
            for c in range(r):
                image = [(a*x*x + b*x + c) % r for x in range(r)]
                target = [rows[y] for y in image]
                tested += 1
                weights = [0] * r
                for x, y in enumerate(image):
                    weights[y*y % r] += 1
                    weights[x*x % r] -= 1
                assert sum(u != 0 for u in weights) > k
                assert (sum(pow(y, 2*k, r) for y in image) + pow(a, 2*k, r)) % r == 0
                # For each z, any image w must pass every required target row.
                for passing in columns:
                    choices = full
                    for x in passing:
                        choices &= target[x]
                    if not choices:
                        excluded += 1
                        break
    assert tested == excluded == (r - 1) * r**2
    print(p, r, s, tested, excluded)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for pair in [(29, 109), (37, 107), (41, 103)]:
        check(*pair)
