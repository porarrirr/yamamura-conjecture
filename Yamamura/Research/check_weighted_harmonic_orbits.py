"""Finite checks for weighted-harmonic-orbits.md. Standard library only."""

from itertools import combinations
from math import gcd, isqrt


def prime(n):
    """Trial division, used only at the small parameters."""
    return n > 1 and all(n % i for i in range(2, isqrt(n) + 1))


def first_prime_after(n):
    m = n + 1
    while not prime(m):
        m += 1
    return m


def check_columns(a, j, p):
    """Compute rank over F_p on exactly the rows 0 through j-1.

    Each subset column is a product of H_j(X^a_i) modulo X^j.
    Reduce its horizontal shifts against the already normalized pivots.
    """
    t, r = 2 ** len(a), sum(a)
    d = t // 4
    width = r * d + 1
    assert p > j > t * (width - 1) + r * t * (t - 1) // 2
    assert d * (width + d * r) * (2 * r) < width * r * t
    products = [[1] + [0] * (j - 1)]
    for step in a:
        new = []
        h = [(i, pow(i // step, -1, p)) for i in range(step, j, step)]
        for v in products:
            w = [0] * j
            for i, value in h:
                for k in range(j - i):
                    w[i + k] += value * v[k]
            new.append([x % p for x in w])
        products.extend(new)
    pivots = {}
    for v in products:
        for u in range(width):
            c = [0] * u + v[:j-u]
            for i in range(j):
                if not c[i]:
                    continue
                if i not in pivots:
                    inv = pow(c[i], -1, p)
                    pivots[i] = [x * inv % p for x in c[i:]]
                    break
                factor = c[i]
                for k, x in enumerate(pivots[i], start=i):
                    c[k] = (c[k] - factor * x) % p
    assert len(pivots) == width * t, (a, j, p)
    return len(pivots)


def rank_checks():
    sizes = []
    for k, top in [(2, 7), (3, 6)]:
        t = 2**k
        for a in combinations(range(1, top+1), k):
            r = sum(a)
            cutoff = t * r * (t // 4) + r * t * (t - 1) // 2 + 1
            for j in (cutoff, r * t**2):
                sizes.append(check_columns(a, j, first_prime_after(j)))
    print("rank tests, total columns, largest matrix width:", len(sizes), sum(sizes), max(sizes))


def gcd_degree(a, b, p):
    """Euclidean algorithm over F_p in ascending coefficient order."""
    while b:
        inv = pow(b[-1], -1, p)
        while len(a) >= len(b):
            scale, shift = a[-1] * inv % p, len(a) - len(b)
            for i, x in enumerate(b):
                a[shift + i] = (a[shift + i] - scale * x) % p
            while a and not a[-1]:
                a.pop()
        a, b = b, a
    return len(a) - 1


def leading(n, p):
    power, e = 1, 0
    while power * p <= n:
        power *= p
        e += 1
    return e, n // power


def scale(j, h):
    k = 0
    while (k + 1)**2 * h * 4**(k + 1) <= j:
        k += 1
    return k


def lower_checks():
    count, contacts = 0, []
    for q in range(3, 54, 2):
        if not prime(q):
            continue
        for p in range(2, q*q+1):
            if not prime(p):
                continue
            count += 1
            _, j = leading(q*q, p)
            hpoly = [0] + [pow(i, -1, p) for i in range(1, j+1)]
            g = gcd_degree([1] * q, hpoly, p)
            if not g:
                continue
            assert p != q
            f = next(i for i in range(1, q) if pow(p, i, q) == 1)
            k = scale(j, (q-1) // f)
            assert g % f == 0 and f <= g < j
            assert f**5 < 324 * j * (k+1)**6 * (q-1)**3
            contacts.append((q, p, j, f, g))
    print("lower tests:", count, "contacts (q,p,j,f,gcd degree):", contacts)


def large_control():
    r = 521586584707347 * 2**175 + 1
    q = 2**32 * r + 1
    # An order divisible by 2^175 modulo every prime factor of r.
    assert pow(5, (r-1)//2, r) == r-1 and 2**350 > r
    # An order divisible by r modulo every prime factor of q.
    assert pow(2, q-1, q) == 1 and gcd(pow(2, 2**32, q) - 1, q) == 1 and r*r > q
    n = q*q
    assert q % 3 == 2 and n.bit_length() == 512 and n >> 509 == 6
    assert leading(n, 3) == (322, 2)
    k = scale(q-1, 2**32)
    assert k == 105
    assert r**16 < 6**8 * q**15
    assert r**5 > 324 * q**4 * (1 + q.bit_length())**6
    # If f is any multiple of r, the index h may drop below 2^32.
    # Check even this larger range of k separately.
    for i in range(33):
        f = r * 2**i
        kmax = scale(q-1, (q-1)//f)
        assert f**5 > 324 * (q-1)**4 * (kmax+1)**6
    print("q =", q, "r =", r, "scale for f=r:", k)
    # Signs for the actual pair of resultants, exempting this q from Residual.
    for p, e, pair in [(13, 138, (-1, -1)), (37, 98, (1, 1)),
                       (79, 81, (-1, 1)), (401, 59, (1, -1))]:
        assert prime(p) and leading(n, p) == (e, 2)

        def sign(i):
            y = pow(3 * (pow(2, i, p) + 1), (p-1)//2, p)
            assert y in (1, p-1)
            return 1 if y == 1 else -1

        assert (sign(q), sign(q)*sign(n)) == pair
        print("p, e, signs:", p, e, pair)


if __name__ == "__main__":
    rank_checks()
    lower_checks()
    large_control()
