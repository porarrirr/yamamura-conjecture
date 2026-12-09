"""Exact arithmetic controls for bounded-index signed-order obstruction.
No prime-gap or density search; the proof is in the companion note.
"""
from math import isqrt, prod


def primes():
    yield 2
    p = 3
    while True:
        if all(p % d for d in range(3, isqrt(p) + 1, 2)):
            yield p
        p += 2


def forms(shifts, K):
    return [(c, k, j, eps) for c in shifts for k in range(1, K + 1)
            for j in range(1, k + 1) for eps in (-1, 0, 1)]


def value(s, form):
    c, k, j, eps = form
    return j * (s*s + c) + eps*k


def add_crt(a, M, r, q):
    return a + M * (((r-a) * pow(M, -1, q)) % q), M*q


def construct(shifts, K):
    a, M = 1, 2
    cert = {}
    for form in forms(shifts, K):
        for q in primes():
            if q <= max(K, 2) or M % q == 0:
                continue
            root = next((r for r in range(q) if value(r, form) % q == 0), None)
            if root is None:
                continue
            cert[form] = (q, root)
            a, M = add_crt(a, M, root, q)
            break
    assert a % 2 == 1
    assert all(value(a, f) % q == 0 and a % q == r
               for f, (q, r) in cert.items())
    assert M == 2*prod(q for q, r in cert.values())
    return a, M, cert


def check_progression(shifts, K):
    a, M, cert = construct(shifts, K)
    counts = 0
    for t in range(1, 13):
        s = a + t*M
        n = s*s
        assert n > max(map(abs, shifts)) + K*(max(map(abs, shifts))+1)
        for f, (q, _) in cert.items():
            c, k, j, eps = f
            if (n+c) % k:
                continue
            d = (n+c)//k
            h = j*d+eps
            assert h > 1 and h % q == 0
            # If h is a prime power, its base must be q.
            while h % q == 0:
                h //= q
            if h == 1:
                assert q in {x[0] for x in cert.values()}
            counts += 1
    print(f"CRT: {len(cert)} distinct prime constraints, modulus bits={M.bit_length()}, {counts} exact admissible-integrality controls")


def check_hard_block():
    # A small nontrivial signed shift; the proof needs only S={3,7,13}.
    # n-3 divisible by 13, n-2 divisible by 7, n-1 divisible by 3.
    a, M = 1, 2
    for q, r in [(13, 4), (7, 3), (3, 1)]:
        a, M = add_crt(a, M, r, q)
    assert all((a*a-2+eps) % q == 0
               for eps, q in [(-1, 13), (0, 7), (1, 3)])
    Q = 1 << 7386  # existing #52 return, verified here independently
    for q in (3, 7, 13):
        b, power = 0, 1
        while power*q <= 3*Q//2:
            b, power = b+1, power*q
        assert 7*Q <= 8*power and 2*power <= 3*Q
        print(f"hard block: p={q}, e={b}")
    low = isqrt(3*Q//2-1)+1
    high = isqrt(7*Q//4-1)
    s = low + (a-low)%M
    assert s <= high and s % M == a
    n = s*s
    assert 3*Q <= 2*n and 4*n < 7*Q
    assert all((n-2+eps) % q == 0
               for eps, q in [(-1, 13), (0, 7), (1, 3)])
    print(f"hard block CRT: a={a}, M={M}, n bits={n.bit_length()}")


if __name__ == '__main__':
    check_progression((-9, -4, -2, 0, 2, 4, 9), 4)
    check_hard_block()
