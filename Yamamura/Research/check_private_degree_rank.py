"""Finite checks for distinct odd-square degrees. Standard Python, no arguments."""

from math import gcd, isqrt


def factors(n):
    """Distinct prime factors in increasing order, for n > 1."""
    for d in range(2, isqrt(n) + 1):
        if d * d > n:
            break
        if n % d == 0:
            yield d
            while n % d == 0:
                n //= d
    if n > 1:
        yield n


def prime(n):
    return n > 1 and next(factors(n)) == n


def digit(p, j):
    """C_j modulo p² at exponent 4. Group the terms by i modulo p."""
    assert 0 <= j < p
    mod = p * p
    w = pow(-2, p**3, mod)
    # The only indices divisible by p are p and 2p.
    total = pow(w, p, mod) + pow(w, 2*p, mod) * pow(2, -1, mod)
    # At i = r, p+r, 2p+r the contributions after removing p are
    # w^r/r times 1, -2, 4 mod p; the last one occurs exactly for r <= j.
    u = 1
    for r in range(1, p):
        u = u * w % p
        total += p * ((3 if r <= j else -1) * u * pow(r, -1, p) % p)
    return total % mod


def direct(p, n):
    """Evaluate p^4 F_n(-2) term by term after reducing each fraction."""
    assert 2*p**4 <= n < 3*p**4
    top, mod = p**4, p*p
    value = top
    # For 11,19 visit every term. For 43,59 skip indices with v_p(k)<3
    # since top/k then vanishes mod p². No Teichmüller substitution here.
    step = 1 if p < 20 else p**3
    for k in range(step, n + 1, step):
        g = gcd(top, k)
        if top // g % mod:
            value += (top // g) * pow(k // g, -1, mod) * pow(-2, k, mod)
    return value % mod


def small_controls():
    for p in (11, 19, 43, 59):
        q = (p-1)//2
        m = next(u for u in range(isqrt(2*p**4)+1, isqrt(3*p**4)+1)
                 if u % 2 and u % q == 0 and u % p)
        j = m*m // p**3 - 2*p
        c = digit(p, j)
        assert c == direct(p, m*m) and c % p == 0
        print("direct", p, m, j, c//p)


def check():
    # T=floor(2^37 sqrt(13/8)), P=sqrt(T), width=floor(T^(13/20)).
    t = isqrt(13 * 2**71)
    width = 0
    for bit in reversed(range(t.bit_length())):
        trial = width + (1 << bit)
        if trial**20 <= t**13:
            width = trial
    assert width**20 <= t**13 < (width+1)**20
    lo = isqrt(isqrt(41*t*t//100))
    hi = isqrt(isqrt(43*t*t//100))
    labels = []
    for p in range(lo+1, hi+1):
        if p % 8 != 3 or not prime(p) or 100*p**4 >= 43*t*t:
            continue
        q = (p-1)//2
        s = max(factors(q))
        if gcd(q, 30) != 1 or s**10 <= t**3 or pow(-2, q//s, p) == 1:
            continue
        assert 41*t*t < 100*p**4 < 43*t*t
        assert prime(s) and q % s == 0 and pow(-2, q, p) == 1
        labels.append((p, q, s))
    assert len(labels) == len({s for _, _, s in labels}) == 18
    print("of which s exceeds P^0.609", sum(s**2000 > t**609 for _, _, s in labels))

    roots = []
    print("T, width", t, width)
    print("p q s m j C_j/p")
    for p, q, s in labels:
        step = 30*q
        residue = q * pow(q, -1, 30)
        start = t + 1 + (residue-t-1) % step
        for m in range(start, t+width+1, step):
            if m % p == 0 or any(m % v == 0 for _, _, v in labels if v != s):
                continue
            n = m*m
            assert 2*p**4 <= n < 3*p**4
            j = n//p**3 - 2*p
            c = digit(p, j)
            assert c % p == 0
            if c:
                break
        else:
            raise AssertionError(("no suitable root", p))
        assert t < m <= t+width and m % 30 == 1
        assert 1 < q < m and m % q == 0 and m % p != 0
        assert 6 * 2**74 < 4*n < 7 * 2**74
        roots.append(m)
        print(p, q, s, m, j, c//p)

    assert len(set(roots)) == len(labels)
    for i, (p, q, s) in enumerate(labels):
        for k, m in enumerate(roots):
            n = m*m
            assert 2*p**4 <= n < 3*p**4
            assert (m % s == 0) == (i == k)
            assert (pow(2, n, p) == p-1) == (i == k)
    print("diagonal, cross, span", len(roots), len(roots)*(len(roots)-1),
          max(roots)-min(roots))


if __name__ == "__main__":
    small_controls()
    check()
