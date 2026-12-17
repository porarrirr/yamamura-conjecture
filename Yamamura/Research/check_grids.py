"""Integer controls for the additive-grid determinant at q = 23 and q = 719."""
from itertools import permutations
from math import factorial, gcd, isqrt, lcm, prod


def prime(n):
    return n >= 2 and all(n % a for a in range(2, isqrt(n) + 1))


def check_grid(q, u, v, p):
    assert prime(q) and prime(p) and p != q
    t = len(u)
    assert len(v) == len(set(u)) == len(set(v)) == t == q * q // p < q
    assert all(0 <= x < q for x in u + v)
    assert all(pow(x + y, (q - 1) // 2, q) == 1 for x in u for y in v)


def norm(a):
    # Multiplication by a(X) on the integral basis modulo Phi_q.
    q = len(a)
    m = [[a[(i - j) % q] - a[(q - 1 - j) % q] for j in range(q - 1)]
         for i in range(q - 1)]
    previous = 1
    for k in range(q - 2):
        pivot = m[k][k]
        assert pivot
        for i in range(k + 1, q - 1):
            for j in range(k + 1, q - 1):
                entry = pivot * m[i][j] - m[i][k] * m[k][j]
                m[i][j], rem = divmod(entry, previous)
                assert not rem
        previous = pivot
    return abs(m[-1][-1])


def small_control():
    q, u, v, p = 23, [0, 1, 4], [2, 8, 12], 173
    check_grid(q, u, v, p)
    n, t, degree = q * q, len(u), q - 1
    L = lcm(*range(1, n + 1))

    def value(h):
        a = [L] + [0] * (q - 1)
        for j in range(1, n + 1):
            a[h * j % q] += L // j
        return a

    # Compute det(A(X^(u_i+v_j))) modulo X^q - 1.
    det = [0] * q
    for perm in permutations(range(t)):
        inv = sum(x > y for i, x in enumerate(perm) for y in perm[i+1:])
        term = [(-1)**inv] + [0] * (q - 1)
        for x, j in zip(u, perm):
            a = value(x + v[j])
            term = [sum(b * a[(k - i) % q] for i, b in enumerate(term))
                    for k in range(q)]
        det = [a + b for a, b in zip(det, term)]

    M = prod(r ** (t - n // r) for r in range(n // t + 1, n + 1) if prime(r))
    assert all((a - det[-1]) % M == 0 for a in det[:-1])
    D = norm(det)
    R = norm(value(1))
    assert D % p and D % (M**degree) == 0
    # Since 1 and 2 are squares, a common ideal would divide both elements.
    assert pow(2, degree // 2, q) == 1
    assert gcd(R, norm([a + b for a, b in zip(value(1), value(2))])) == 1
    bound = factorial(t) * sum(value(1))**t
    assert M**degree <= D <= bound**degree
    print('q=23 bits for R, norm(det), M, bound:',
          R.bit_length(), D.bit_length(), M.bit_length(), bound.bit_length())


if __name__ == '__main__':
    small_control()
    check_grid(719, [0, 1, 176, 348, 126, 373, 50, 37, 246, 652],
               [24, 74, 80, 174, 244, 252, 289, 378, 391, 400], 51691)
    print('q=719 grid and band prime passed')
