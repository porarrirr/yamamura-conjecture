"""Exact proper-minor check for the harmonic trace criterion. Python 3.9+."""
from math import gcd, isqrt, lcm


def moments(n, power, period=None):
    """[X^0] X^i (1-X)^power A in the cyclic group ring of order period (default n)."""
    scale = lcm(*range(1, n + 1))
    period = period or n
    a = [scale] + [0] * (period - 1)
    for i in range(1, n + 1):
        a[i % period] += scale // i
    for _ in range(power):
        a = [x - a[i - 1] for i, x in enumerate(a)]
    return [a[-i % period] for i in range(2 * period - 3)]


def eliminate(h, indices, extra=None):
    """Leading determinants, by fraction-free elimination in a specified basis subset."""
    columns = list(indices) + ([] if extra is None else [extra])
    a = [[h[i + j] for j in columns] for i in indices]
    ds = []
    previous = 1
    for k, row in enumerate(a):
        pivot = row[k]
        if not pivot:
            raise ValueError("singular flag, choose another basis")
        ds.append(pivot)
        for i in range(k + 1, len(a)):
            for j in range(i, len(columns)):
                q, r = divmod(pivot * a[i][j] - row[i] * row[j], previous)
                assert not r
                a[i][j] = q
                if j < len(a):
                    a[j][i] = q
        previous = pivot
    return ds, a


def collision_content(h, m):
    # Solve for the final adjugate column using only the first m-1 rows.
    ds, rows = eliminate(h, range(m - 1), m - 1)
    w = [0] * (m - 1) + [ds[-1]]
    for i in reversed(range(m - 1)):
        w[i], rem = divmod(-sum(rows[i][j] * w[j] for j in range(i + 1, m)), ds[i])
        assert not rem
    c = gcd(*w)
    return c // (c & -c)


def jacobi(a, b):
    assert b > 0 and b % 2
    sign = 1
    a %= b
    while a:
        while a % 2 == 0:
            a //= 2
            if b % 8 in (3, 5):
                sign = -sign
        if a % 4 == b % 4 == 3:
            sign = -sign
        a, b = b % a, a
    assert b == 1
    return sign


def supported_part(a, c):
    """Largest positive divisor of |a| supported on the odd primes of c."""
    d = gcd(a, c)
    while (e := gcd(a // d, d)) > 1:
        d *= e
    return d


def symbol(a, b, c):
    """Product of (a,b)_p over odd p dividing odd c, without factoring."""
    assert a and b and c > 0 and c % 2
    out = 1
    while True:
        g = gcd(a, b)
        u, v = a // g, b // g
        out *= jacobi(v, supported_part(u, c)) * jacobi(u, supported_part(v, c))
        if g == 1:
            return out
        # (gu,gv) = (u,v) (g,-uv). The absolute product decreases.
        a, b = g, -u * v


def hasse(d, c):
    result = 1
    for a, b in zip(d, d[1:]):
        result *= symbol(a, -b, c)
    return result


def dyadic_sign(d):
    def parts(x):
        t = x & -x
        return t.bit_length() - 1, x // t % 8

    parity = 0
    for a, b in zip(d, d[1:]):
        e, u = parts(a)
        f, v = parts(-b)
        parity += ((u - 1) // 2) * ((v - 1) // 2)
        parity += e * ((v * v - 1) // 8) + f * ((u * u - 1) // 8)
    return (-1) ** (parity % 2)


def check(n, power):
    m = n - 1
    M = 1 << (n.bit_length() - 1)
    assert n % 2 and isqrt(n)**2 == n and 6 * M < 4 * n < 7 * M
    h = moments(n, power)
    c = collision_content(h, m)
    required = -1 if power == 2 else 1
    signs = []
    for omitted in (m - 1, 2, 4):
        d, _ = eliminate(h, [i for i in range(m) if i != omitted])
        signs.append(symbol(d[-1], -1, c) * hasse(d, c))
    print(n, 'U' if power == 2 else 'V', 'odd content', c,
          'products', signs, 'required', required,
          'nonsquare' if any(s != required for s in signs) else 'undecided')


def singleton_check(q, power, exclude=1):
    """Separate full-form test for n = q^2, q an odd prime in strict Q3."""
    n = q * q
    h = moments(n, power)
    c = collision_content(h, n - 1)
    lower = abs(eliminate(moments(n, 1, q), range(q - 1))[0][-1])
    d, _ = eliminate(h, range(n - 1))
    required = -1 if power == 2 else 1
    assert d[-1] % 8 == 1 and dyadic_sign(d) == required
    inside = hasse(d, c * lower * exclude)
    print(n, 'U' if power == 2 else 'V', 'excluded product', inside,
          'remaining product', required * inside)
    return required * inside


if __name__ == '__main__':
    for degree in (25, 49):
        for exponent in (2, 1):
            check(degree, exponent)
    print('Separate full-form checks')
    for prime in (5, 7):
        for exponent in (2, 1):
            singleton_check(prime, exponent)
    print('Also exclude three known primes at 25')
    outside = singleton_check(5, 2, 4572551 * 19970551 * 343274051)
    assert outside == -1
