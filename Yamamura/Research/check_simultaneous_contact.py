"""Split two-layer contacts for shifted harmonic polynomials. Python 3.14."""
from collections import Counter, defaultdict
from math import isqrt, prod


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def chi(a, p):
    v = pow(a, (p - 1) // 2, p)
    return -1 if v == p - 1 else v


def values(n, p, z, depth):
    m = p**depth
    root = pow(z, p**(depth - 1), m)
    assert root % p == z and pow(root, n, m) == 1
    coefficients = [1] + [pow(k, -1, m) for k in range(1, n + 1)]
    out = {}
    for i in range(1, n):
        x, s = pow(root, i, m), 0
        for a in reversed(coefficients):
            s = (s*x + a) % m
        out[i] = s
    return out


def check(q, p, z, i, j):
    e = values(q*q, p, z, 3)
    d = 1 + int((e[i]-e[j]) % p**2 == 0)
    assert e[i] != e[j] and e[i] % p == e[j] % p
    a, b = e[i] // p**d, e[j] // p**d
    c, h = (
        prod((e[k]-e[i]) % p for k in e if k != i and k % q == 0) % p,
        prod((e[k]-e[i]) % p for k in e if k != j and k % q != 0) % p)
    assert c*h % p and (a-b) % p
    counts = Counter((chi(c*(x+a), p), chi(h*(x+b), p)) for x in range(p))
    for s in (-1, 1):
        for t in (-1, 1):
            assert 4*counts[s, t] == (p-2-s*chi(c*(a-b), p)
                                       - t*chi(h*(b-a), p) - s*t*chi(c*h, p))
    print(q, p, z, i, j, e[i] % p, d, c, h,
          counts[1, 1], counts[-1, -1])
    if d == 2:
        assert (q, p, e[i], e[j]) == (5, 151, 2991398, 848104)
        assert Counter((chi(c*x, p), chi(h*x, p)) for x in range(1, p)) == {
            (1, 1): 75, (-1, -1): 75}


def census(q):
    n = q*q
    examined = pairs = 0
    actual = []
    for p in range(2*n+1, 100001, 2*n):
        if not prime(p):
            continue
        examined += 1
        z = next(pow(u, (p-1)//n, p) for u in range(2, p)
                 if pow(u, (p-1)//q, p) != 1)
        assert pow(z, n, p) == 1 and pow(z, q, p) != 1
        groups = defaultdict(list)
        for i, v in values(n, p, z, 1).items():
            groups[v].append(i)
        for v, indices in groups.items():
            low = [i for i in indices if i % q == 0]
            high = [i for i in indices if i % q != 0]
            if v == 0:
                actual.append((p, low, high))
                assert not (low and high)
            if len(low) == len(high) == 1:
                check(q, p, z, low[0], high[0])
                pairs += 1
    if q == 5:
        assert (examined, pairs, actual) == (486, 4, [(751, [5], [])])
        z = next(pow(u, 30, 751) for u in range(2, 751)
                 if pow(u, 150, 751) != 1)
        lifted = values(25, 751, z, 2)[5]
        assert lifted % 751 == 0 and lifted != 0
        print("F25 at the unique critical zero mod 751^2:", lifted)
    else:
        assert (examined, pairs, actual) == (222, 3, [])
    print(q, examined, pairs, actual)


if __name__ == '__main__':
    for q in (5, 7):
        census(q)
