"""Finite consistency checks for fixed-prime-pair-removal.md, Python 3.14."""
from itertools import product
from math import gcd, isqrt, lcm


def shift(x, j, n):
    j %= n
    return (x >> j) | ((x % (1 << j)) << (n - j))


def trace_word(depths, base):
    w = 0
    for i, d in enumerate(depths):
        if d % 2:
            w ^= shift(base, -i, len(depths))
    return w


def remove(depths, base):
    """A single completely split p. Use all gcds from the pre-stage depths."""
    n = len(depths)
    jvec = list(depths)
    removed = correction = 0
    for s in range(1, n.bit_length()):
        step = n >> s
        nxt = jvec.copy()
        for j in range(step, n // 2 + 1, 2 * step):
            for i in range(n // 2 if s == 1 else n):
                k = (i + j) % n
                d = min(jvec[i], jvec[k])
                nxt[i] -= d
                nxt[k] -= d
                removed += d
                if d % 2:
                    correction ^= shift(base, -i, n) ^ shift(base, -k, n)
        assert min(nxt) >= 0
        assert all(sum(v > 0 for v in nxt[r::step]) <= 1 for r in range(step))
        jvec = nxt
    assert sum(depths) == 2 * removed + sum(jvec)
    assert trace_word(depths, base) ^ correction == trace_word(jvec, base)
    return jvec


def check_depths(n):
    base = 1  # A basis word suffices by cyclicity and linearity.
    for x in product(range(3), repeat=n):
        remove(x, base)
    cases = [(x, remove(x, base)) for x in product(range(2), repeat=n)]
    for x, u in cases:
        for y, v in cases:
            common = [min(sum(u), sum(v)) if sum(u) and sum(v) and
                      (u.index(max(u)) - v.index(max(v))) % n == j else 0
                      for j in range(n)]
            assert sum(common) == min(sum(u), sum(v))
            if (sum(x) + sum(y)) % 2 == 0:
                a = b = 0
                for j, d in enumerate(common):
                    if d % 2:
                        w = shift(base, -u.index(max(u)), n)
                        a ^= w
                        b ^= shift(w, j, n)
                assert (a, b) == (trace_word(u, base), trace_word(v, base))
    print(f'N={n}: {3**n} single depth vectors, {4**n} ordered binary pairs')


def check_columns(n):
    # Work in the t basis, where T = 1 + t.
    k = n // 2
    mask = (1 << n) - 1

    def rotate(x, j):
        for _ in range(j):
            x ^= (x << 1) & mask
        return x

    for x in range(1 << n):
        w = 0
        for i in range(n):
            if (x >> i) & 1:
                w ^= rotate(1, -i % n)
        for delta in range(2):
            if x ^ shift(x, k, n) == delta * mask:
                u = (x & ((1 << k) - 1)).bit_count() % 2
                assert w % (1 << (k + 1)) == (delta << (k-1)) + ((delta ^ u) << k)
    # After subtracting the prescribed L_j this is a linear problem.
    for subset in range(1, 1 << n):
        js = [j for j in range(n) if (subset >> j) & 1]
        a = js[0]
        span = {(0, 0)}
        for j in js:
            for i in range(k+1, n):
                bit = 1 << i
                span |= {(u ^ bit, v ^ rotate(bit, j)) for u, v in span}
        g = gcd(n, *(j-a for j in js))
        d = min(n, k+1+g)
        expected = {(u, rotate(u, a) ^ z)
                    for u in range(0, 1 << n, 1 << (k+1))
                    for z in range(0, 1 << n, 1 << d)}
        assert span == expected
    print(f'N={n}: {1 << n} words, {mask} nonempty direction sets')


def resultant(d, coeff, q=5):
    # Bareiss determinant of multiplication by A modulo Phi_q or Phi_(q^2).
    step = d // q
    size = (q-1) * step
    a = [[0] * size for _ in range(size)]
    for j in range(size):
        for i, c in enumerate(coeff):
            r = (i+j) % d
            if r < size:
                a[r][j] += c
            else:
                for t in range(1, q):
                    a[r-t*step][j] -= c
    prev = 1
    for i in range(size-1):
        pivot = a[i][i]
        assert pivot
        for j in range(i+1, size):
            for k in range(i+1, size):
                a[j][k], rem = divmod(pivot*a[j][k] - a[i][k]*a[j][i], prev)
                assert not rem
        prev = pivot
    return a[-1][-1]


def word(p, z):
    assert all(p % j for j in range(2, isqrt(p)+1))
    assert z != 1 and pow(z, 5, p) == 1
    return sum((pow(1-pow(z, u, p), (p-1)//2, p) == p-1) << i
               for i, u in enumerate((1, 2, 4, 3)))


def check_five():
    l = lcm(*range(1, 26))
    a = [l] + [l//i for i in range(1, 26)]
    r, s = (resultant(d, a) for d in (5, 25))
    assert (l//25) % 5 == 1 and r % 8 == s % 8 == 1 and r % 3 == s % 3 == 2
    roots = [z for z in range(2, 31) if pow(z, 5, 31) == 1 and
             sum(c * pow(z, i, 31) for i, c in enumerate(a)) % 31 == 0]
    assert roots == [2, 4] and r % 31**2 == 0 and r % 31**3 and s % 31
    assert word(31, 2) ^ word(31, 4) == 0b0101
    assert r % 751**2 == 126*751 and s % 751 == 136
    print('q=5 actual: gcd(R,S) =', gcd(r,s), 'roots mod 31 =', roots,
          'R/751 mod 751 =', (r//751) % 751, 'S mod 751 =', s % 751)
    p, z, t, y = 601, 32, 7001, 755
    d = p*t
    assert d % 8 == 1 and d % 3 == 2 and p % 25 == t % 25 == 1
    assert gcd(d*29, r*s) == 1
    x1, x2 = word(p, z), word(t, y)
    assert (x1 ^ x2, x1 ^ shift(x2, 1, 4)) == (15, 0)
    x3 = word(t, pow(y, 2, t))
    assert (x1 ^ x3, x1 ^ shift(x3, 2, 4)) == (0, 0)
    assert 29 % 5 == 4 and (-1)**((29+1)//2) == -1
    for prime in (101, 401):
        assert pow(5, (prime-1)//4, prime) == 1
    print('q=5 model: D =', d, 'words in index order =',
          *(f'{x:04b}'[::-1] for x in (x1, x2, x3)))


def check_seven():
    l = lcm(*range(1, 50))
    assert pow(l//49, 3, 7) == 6 and l//32 % 4 == 3
    a = [l] + [l//i for i in range(1, 50)]
    r, s = (resultant(d, a, 7) for d in (7, 49))
    assert r % 3 == s % 3 == 1 and r % 8 == s % 8 == 1
    assert 97 % 49 == 48 and 97 % 4 == 1 and pow(-7, 48, 97) == 96
    assert (r % 97, s % 97) == (96, 42) and pow(r*s, 48, 97) == 96
    print('q=7 actual: R,S mod 97 =', r % 97, s % 97)


if __name__ == '__main__':
    for size in (2, 4, 8):
        check_depths(size)
        check_columns(size)
    check_five()
    check_seven()
