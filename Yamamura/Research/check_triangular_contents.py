"""Small exact controls for §6 of triangular-harmonic-shifts.md. Python 3.12."""

from math import gcd, lcm


def fold(a, size):
    out = [0] * size
    for i, x in enumerate(a):
        out[i % size] += x
    return out


def cyclic(a, b):
    n = len(a)
    assert len(b) == n
    out = [0] * n
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[(i + j) % n] += x * y
    return out


def push(a, q):
    """Product over Y^q=X by Newton identities in Z[X]/(X^q-1)."""
    base = fold(a, q*q)
    power = [1] + [0] * (q*q-1)
    symmetric = [[1] + [0] * (q-1)]
    traces = []
    for i in range(1, q+1):
        power = cyclic(power, base)
        traces.append([q*x for x in power[::q]])
        total = [0] * q
        for k, trace in enumerate(traces, 1):
            term = cyclic(symmetric[i-k], trace)
            total = [x + (-1)**(k-1) * y for x, y in zip(total, term)]
        assert all(x % i == 0 for x in total)
        symmetric.append([x // i for x in total])
    return symmetric[q]


def content(a, q, h):
    """Use the unique order-h subgroup of the nonzero residues modulo q."""
    subgroup = [u for u in range(1, q) if pow(u, h, q) == 1]
    assert len(subgroup) == h
    b = [1] + [0] * (q-1)
    for u in subgroup:
        inv = pow(u, -1, q)
        b = cyclic(b, [a[(i*inv) % q] for i in range(q)])
    return gcd(*(x - b[-1] for x in b[:-1]))


def direct(a, q, j):
    """Independent determinant in Z[X]/Phi_(q^j) by fraction-free elimination."""
    d = q**j
    b = fold(a, d)
    size = d-d//q
    # Column k comes from shifting by k, then reducing the top d/q powers.
    mat = [[b[(i-k) % d] - b[(size + i % (d//q) - k) % d]
            for k in range(size)] for i in range(size)]
    prev = 1
    for k in range(size-1):
        pivot = next(i for i in range(k, size) if mat[i][k])
        mat[pivot], mat[k] = mat[k], mat[pivot]
        row = mat[k]
        for i in range(k+1, size):
            other = mat[i]
            for t in range(k+1, size):
                num = other[t]*row[k] - other[k]*row[t]
                other[t], rem = divmod(num, prev)
                assert rem == 0
        prev = row[k]
    return abs(mat[-1][-1])


def depth(x, p):
    assert x > 0
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def check(a, q, h, extra=()):
    r = (q-1) // h
    assert q-1 == h*r and gcd(h, r) == 1
    c = (content(fold(a, q), q, h), content(push(a, q), q, h))
    norms = (direct(a, q, 1), direct(a, q, 2))
    for v, norm in zip(c, norms):
        assert v > 0 and norm > 0 and norm % v**r == 0
    for p in range(2, 301):
        if p == q or any(p % i == 0 for i in range(2, p)):
            continue
        f = next(k for k in range(1, q) if pow(p, k, q) == 1)
        if f % r == 0:
            for v, norm in zip(c, norms):
                assert r*depth(v, p) == depth(norm, p)
    for p, expected in extra:
        assert tuple(depth(v, p) for v in c) == expected
    return c


def main():
    for q, h in [(7, 2)]:
        for b in [1, 3]:
            n = (b*q)**2
            scale = lcm(*range(1, n+1))
            a = [scale] + [scale // k for k in range(1, n+1)]
            print("actual", q, b, check(a, q, h))

    # Synthetic controls. At order seven the period t=X+X^2+X^4
    # satisfies t^2+t+2=0. The constants 12 and 190 give depths 1 and 2.
    for c, level in [(12, 1), (190, 2)]:
        lower = [c, 1, 1, 0, 1] + [0]*44
        upper = [0]*49
        upper[0] = c
        for i in (7, 14, 28):
            upper[i] = 1
        both = cyclic(lower, upper)
        print("period", c, check(both, 7, 2, [(67, (level, 7*level))]))


if __name__ == "__main__":
    main()
