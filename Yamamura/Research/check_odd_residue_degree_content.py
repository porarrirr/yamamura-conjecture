"""Exact integer controls for coset-transversal coefficient content."""
from math import gcd, lcm, isqrt


def coeffs(n, q):
    L = lcm(*range(1, n + 1))
    c = [L] + [0] * (q - 1)
    for i in range(1, n + 1):
        c[i % q] += L // i
    return c


def reduce_coeffs(a):
    return [0] + [x - a[0] for x in a[1:]]


def multiply(a, b):
    q = len(a)
    out = [0] * q
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    out[(i + j) % q] += x * y
    return reduce_coeffs(out)


def content(q, h, c):
    H = {i for i in range(1, q) if pow(i, h, q) == 1}
    assert len(H) == h
    unused = set(range(1, q))
    reps = []
    while unused:
        i = min(unused)
        reps.append(i)
        unused.difference_update(i * j % q for j in H)
    a = reduce_coeffs([1] + [0] * (q - 1))
    scale = 1
    for g in reps:
        b = [0] * q
        for j, x in enumerate(c):
            b[g * j % q] = x
        a = multiply(a, reduce_coeffs(b))
        z = gcd(*a)
        assert z > 0
        scale *= z
        a = [x // z for x in a]
    return scale


def autocorrelation_content(c):
    q = len(c)
    b0 = sum(x * x for x in c)
    vals = []
    for k in range(1, q):
        b = sum(c[j] * c[(j + k) % q] for j in range(q))
        squares = sum((c[j] - c[(j + k) % q]) ** 2 for j in range(q))
        assert 2 * (b0 - b) == squares
        vals.append(b0 - b)
    return gcd(*vals)


def det(a):
    a = [row[:] for row in a]
    n = len(a)
    prev, sign = 1, 1
    for k in range(n - 1):
        i = next((i for i in range(k, n) if a[i][k]), None)
        if i is None:
            return 0
        if i != k:
            a[k], a[i] = a[i], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = a[i][j] * pivot - a[i][k] * a[k][j]
                assert num % prev == 0
                a[i][j] = num // prev
            a[i][k] = 0
        prev = pivot
    return sign * a[-1][-1]


def norm(c):
    q = len(c)
    cols = [reduce_coeffs([c[(i - j) % q] for i in range(q)])[1:]
            for j in range(1, q)]
    return abs(det([list(row) for row in zip(*cols)]))


def vp(a, p):
    assert a > 0
    v = 0
    while a % p == 0:
        a //= p
        v += 1
    return v


def prime(p):
    return p > 1 and all(p % i for i in range(2, isqrt(p) + 1))


def hard(n):
    k = n.bit_length() - 1
    return 3 * (1 << k) <= 2 * n and 4 * n < 7 * (1 << k)


def main():
    # Actual positive-content control, outside the odd-square scope.
    c = coeffs(15, 5)
    R, C = norm(c), content(5, 2, c)
    assert (R, C) == (6398593347412151123221, 4019)
    assert prime(4019) and 4019 % 5 == 4
    assert vp(R, 4019) == 2 * vp(C, 4019) == 2
    assert R % C**2 == 0
    # Synthetic odd-degree control; not a harmonic norm or a conjecture witness.
    c = [-1, 4, 5, 1, 0, 0, 0]
    R, C = norm(c), content(7, 3, c)
    assert (R, C) == (10648, 22)
    assert vp(R, 11) == 3 * vp(C, 11) == 3
    assert R % C**3 == 0
    assert C == autocorrelation_content(c)
    # For these prime squares all odd prime divisors of q-1 are covered.
    for q, h in [(7, 3), (29, 7), (41, 5), (59, 29), (83, 41)]:
        n = q*q
        assert prime(q) and prime(h) and hard(n)
        assert [p for p in range(3, q, 2) if prime(p) and (q-1) % p == 0] == [h]
        c = coeffs(n, q)
        assert content(q, h, c) == 1
        if q == 2*h + 1:
            assert autocorrelation_content(c) == 1
        print(f"hard prime square {n}, q={q}, h={h}: content=1")
    assert hard(441) and content(7, 3, coeffs(441, 7)) == 1
    print("actual and synthetic positive-content controls, five hard prime-square exclusions, one composite control: PASS")


if __name__ == "__main__":
    main()
