"""Exact integer checks for long-cauchy-rows.md. Python standard library only."""

from itertools import permutations
from math import isqrt, prod


def check_parameters(t, u, length, h, r):
    """w, K, M, A as in the proof; return the strict height threshold for u."""
    w = h * (r + 1)
    d = length + 1 - 2 * w
    assert d > 0
    k = (w * u + d - 1) // d
    m = 2 * k
    a = w * (k - 1)
    assert 0 < length < t and 1 <= k <= u and m <= 2**h
    assert k * (a + 1) + w * k * (k - 1) < m * (a + 1)
    assert (length + 1 - w) * k > a + w * u
    height = m * a + w * m * (m - 1)
    assert height < u
    return k, height


def square_cut(b, h, r=0):
    """Uniform threshold for n = (bt)^2. Check at the first integer above it."""
    w = h * (r + 1)
    k = w * b**2 + 1
    height = w * (6 * k**2 - 4 * k)
    threshold = max(height // b**2, 2 * w * k)
    t = threshold + 1
    assert check_parameters(t, b**2 * t, t - 1, h, r) == (k, height)
    return threshold


def uniform_cut(bound, t, h):
    """For any harmonic length <= bound, clipped last rows allowed."""
    u = (bound + t - 1) // t
    d = (t + 1) // 2 - 2 * h
    assert t % 2 == 1 and d > 0 and 2 * h <= d
    assert 4 * h * u <= d * 2**h
    assert 24 * h**3 * u < d**2


def certify_prime(n):
    """Lucas criterion at the three large nodes; trial division at leaves."""
    if n <= 51241:
        assert n > 1 and all(n % j for j in range(2, isqrt(n) + 1))
        return
    g, factors = {
        98481394090065580021: (6, [2, 2, 3, 3, 3, 3, 5, 7, 1049, 8278766717447]),
        8278766717447: (5, [2, 4139383358723]),
        4139383358723: (2, [2, 19, 223, 51241, 9533]),
    }[n]
    assert prod(factors) == n - 1 and pow(g, n - 1, n) == 1
    for p in set(factors):
        certify_prime(p)
        assert pow(g, (n - 1) // p, n) != 1


def ramified_nine():
    # Determinant of multiplication by 2520 H_9 in Z[X]/(X^9-1).
    row = [2520 // (i or 9) for i in range(9)]
    determinant = 0
    for perm in permutations(range(9)):
        inversions = sum(a > b for i, b in enumerate(perm) for a in perm[:i])
        determinant += (-1)**inversions * prod(row[i - j] for i, j in enumerate(perm))
    large = 98481394090065580021
    assert abs(determinant) == 37 * 229 * 367 * 7129 * large
    certify_prime(large)
    assert not bin((3 * large)**2).startswith("0b110")
    print("absolute nine-row determinant", abs(determinant))


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    for b, h in [(3, 7), (5, 9), (7, 10), (11, 12), (17, 13), (101, 19)]:
        print("cofactor", b, "h", h, "exclude t above", square_cut(b, h))
    for r, h in [(1, 5), (9, 8), (99, 12), (999, 15), (9999, 19)]:
        print("at most", r, "survivors, b=1, h", h, "exclude t above", square_cut(1, h, r))
    for q, a, low, high in [
            (3, 1216, (413, 631), (819, 1272)),
            (5, 1222, (413, 933), (821, 1877))]:
        assert bin(q**(2*a)).startswith("0b110")
        for e, (s, h) in [(a, low), (2*a, high)]:
            uniform_cut(q**e, q**s, h)
            print("q", q, "degree exponent", 2*a, "length exponent <=", e,
                  "required exponent >=", 2*a - s + 1)
    ramified_nine()


if __name__ == "__main__":
    main()
