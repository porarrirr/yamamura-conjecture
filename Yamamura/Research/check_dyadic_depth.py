"""Finite controls for dyadic-depth.md. Python standard library."""
from math import lcm


def v2(n):
    assert n > 0
    return (n & -n).bit_length() - 1


def prefix_mark(r, b):
    """Return [Y^0]log(V) - log(V(1)) modulo 2^(r+1)."""
    scale = 1 << r
    precision = r + 1 + (2 * r).bit_length() - 1
    modulus = 1 << precision
    terms = []
    for i in range(1, b + 1):
        if i != scale:
            d = v2(i)
            terms.append((r - d, i - scale,
                          ((scale >> d) * pow(i >> d, -1, modulus)) % modulus))
    terms.sort()
    power = {0: 1}
    value = 0
    for j in range(1, 2 * r + 1):
        nxt = {}
        for k, c in power.items():
            if not c:
                continue
            limit = precision - v2(c)
            for d, e, w in terms:
                if d >= limit:
                    break
                nxt[k + e] = (nxt.get(k + e, 0) + c * w) % modulus
        power = nxt
        denom = v2(j)
        diff = power.get(0, 0) - sum(power.values())
        assert diff % (1 << denom) == 0
        term = (diff >> denom) * pow(j >> denom, -1, modulus)
        value += term if j % 2 else -term
    return value % (2 * scale)


def prefixes():
    b = 6
    result = {2: b}
    assert prefix_mark(2, 6) == 0
    for r in range(3, 14):
        marks = [prefix_mark(r, 2 * b + i) for i in range(2)]
        assert sorted(marks) == [0, 1 << r]
        b = 2 * b + marks.index(0)
        result[r] = b
    assert list(result.values()) == [6, 13, 26, 52, 104, 208, 416,
                                      832, 1664, 3328, 6656, 13313]
    return result


def norm_at_roots(coeffs, d, modulus):
    """det(multiplication by A in (Z/modulus)[X]/(X^d-1))."""
    co = [0] * d
    for i, a in enumerate(coeffs):
        co[i % d] = (co[i % d] + a) % modulus
    # Cyclic permutation of odd size does not change the determinant.
    h = next(j for j, a in enumerate(co) if a % 2 == 1)
    matrix = [[co[(i - j + h) % d] for j in range(d)] for i in range(d)]
    det = 1
    for i, row in enumerate(matrix):
        det = (det * row[i]) % modulus
        s = pow(row[i], -1, modulus)
        nz = [(k, row[k]) for k in range(i + 1, d) if row[k]]
        for other in matrix[i + 1:]:
            u = (s * other[i]) % modulus
            if u:
                for k, a in nz:
                    other[k] = (other[k] - u * a) % modulus
    return det


def direct(m, table):
    n = m * m
    k = n.bit_length() - 1
    big = 1 << k
    assert 6 * big < 4 * n < 7 * big
    top = min(k - 1, v2(n - 1) + 1, max(table))
    modulus = 1 << (top + 1)
    scale = lcm(*range(1, n + 1))
    coeffs = [scale] + [scale // j for j in range(1, n + 1)]
    res = {}
    for d in range(1, n + 1):
        if n % d == 0:
            a = norm_at_roots(coeffs, d, modulus)
            for e, t in res.items():
                if d % e == 0:
                    a = (a * pow(t, -1, modulus)) % modulus
            res[d] = a
            if d > 1:
                # mu(d/3) is odd just when d/3 is squarefree.
                bit = (d % 3 == 0 and
                       all((d // 3) % (i * i) for i in range(2, d + 1)))
                assert a % 8 == 1 + 4 * bit
    full = 1
    for d, a in res.items():
        if d > 1:
            full = (full * a) % modulus
    assert full % 16 == (9 if 8 * n < 13 * big else 1)
    for r in range(2, top + 1):
        assert (full % (2 << r) == 1) == ((n << r) // big == table[r])
    return m, full, modulus, len(res) - 1


if __name__ == "__main__":
    table = prefixes()
    print("prefixes", table)
    rows = []
    for m in range(3, 52, 2):
        n = m * m
        big = 1 << (n.bit_length() - 1)
        if 6 * big < 4 * n < 7 * big:
            rows.append(direct(m, table))
    print("m, W residue, modulus, number of conductors", rows)
