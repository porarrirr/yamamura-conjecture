"""Exact checks for overlapping-cauchy-rows.md. Python standard library only."""

from collections import defaultdict


def primes(n):
    for p in range(2, n + 1):
        if all(p % i for i in range(2, p) if i * i <= p):
            yield p


def value(b, p, x):
    return (1 + sum(pow(x, j, p) * pow(j, -1, p) for j in range(1, b + 1))) % p


def row(a, t, u, y, p, lo=0):
    return sum(pow(y, j, p) * pow(a + j * t, -1, p)
               for j in range(lo, lo + u)) % p


def check_rows():
    """Both clipped intervals. All split fibres for the stated b,t,p."""
    counts = [0] * 4
    for p in primes(47):
        for t in range(2, min(p, 10)):
            if (p - 1) % t:
                continue
            fibres = defaultdict(list)
            for x in range(1, p):
                fibres[pow(x, t, p)].append(x)
            for b in range(t, p):
                v, s = divmod(b, t)
                for y, xs in fibres.items():
                    assert len(xs) == t
                    terms = [value(b, p, x) for x in xs]
                    counts[0] += 1
                    counts[1] += terms.count(0)
                    for a in range(1, t):
                        u = v + int(a <= s)
                        rhs = sum(z * pow(x, -a, p) for x, z in zip(xs, terms))
                        assert (t * row(a, t, u, y, p) - rhs) % p == 0
                        counts[2] += 1
                        for k in range(u):
                            z = a - k * t
                            diff = row(z, t, u, y, p) - pow(y, k, p) * row(a, t, u, y, p)
                            correction = row(z, t, k, y, p) - row(z, t, k, y, p, u)
                            assert (diff - correction) % p == 0
                            counts[3] += 1
    print("fibres, zeros, Fourier identities, shifts", *counts)


def check_square_contacts():
    """The full t^2-th roots for actual constant 1 in two split examples."""
    for t, p in [(5, 751), (7, 197), (9, 163)]:
        assert p in primes(p) and (p - 1) % (t * t) == 0
        nonzero = defaultdict(int)
        for x in range(1, p):
            if pow(x, t*t, p) == 1:
                nonzero[pow(x, t, p)] += int(value(t*t, p, x) != 0)
        assert len(nonzero) == t
        print("t, p, nonzero at parent 1, other counts", t, p, nonzero.pop(1),
              sorted(nonzero.values()))


def budget(q, r, h, w, k, a):
    m = h*h
    assert 2 <= h and 0 < w < q and 0 < k <= m <= q and a > 0
    surplus = (m*a - k*a - 8*w*h*m, (w-r-2*(h-1))*q - m*a,
               q*q - w*q - m*a, k*(q-w) - a - 2*w*q)
    assert surplus[0] > 0 and surplus[1] >= 0 and min(surplus[2:]) > 0
    return surplus


def check_budgets():
    for k in range(2, 4097):
        budget(19456*k**3, 9*k**2-16*k+2, 8*k, 18*k**2, 37*k**2, 2736*k**3)
    print("power substitution", 4095)
    print("threshold surpluses", *budget(1284239, 101, 28, 253, 507, 160401))


if __name__ == "__main__":
    check_rows()
    check_square_contacts()
    check_budgets()
