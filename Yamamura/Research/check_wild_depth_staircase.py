#!/usr/bin/env python3
"""Independent original-coefficient replay; Python 3, no dependencies."""

from math import comb


def unit_coeff(k, p, e, modulus):
    while k % p == 0:
        k //= p
        e -= 1
    scale = p**e
    return 0 if scale >= modulus else scale * pow(k, -1, modulus // scale)


def folded_difference(p, N, a, b, d, modulus, e):
    """A(XY)-A(X) modulo X^d-1 and Phi_(p^b)(Y)."""
    power = p**b
    step = power // p
    phi = power - step
    rows = [[0]*phi for _ in range(d)]
    for k in range(1, N*p**a + 1):
        y = k % power
        if not y:
            continue
        c = unit_coeff(k, p, e, modulus)
        if not c:
            continue
        row = rows[k % d]
        row[0] -= c
        if y < phi:
            row[y] += c
        else:
            for i in range(p-1):
                row[y % step + i*step] -= c
    # All mixed test d are prime: quotient Phi_d(X)=1+...+X^(d-1).
    if d > 1:
        rows = [[x-y for x, y in zip(row, rows[-1])] for row in rows[:-1]]
    return [[x % modulus for x in row] for row in rows]


def xreduce(c, p):
    return tuple((x-c[-1]) % p for x in c[:-1])


def predicted(p, N, b, d, split, ell):
    if d == 1:
        assert ell == 1
        return (-N % p,)
    # N/(1-z) = -(N/d) * sum_j j*z^j, z=X^(p^b).
    simple = [0]*d
    product = [0]*d
    for r in range(ell, p):
        simple[(r*p**(b-1)) % d] += comb(r, ell)*pow(r*r, -1, p)
    for i, v in enumerate(simple):
        for j in range(1, d):
            product[(i+j*p**b) % d] -= (N//d)*v*j
    poly = xreduce(product, p)
    return poly if split is None else (sum(c*pow(split, i, p)
                                           for i, c in enumerate(poly)) % p,)


def check(p, N, a, b, d, ell, split=None):
    h = 0
    while p**(h+1) <= N:
        h += 1
    e = h+a
    scale = p**(h+2*(a-b)+1+(d > 1))
    modulus = p*scale
    rows = folded_difference(p, N, a, b, d, modulus, e)
    assert all(c % scale == 0 for row in rows for c in row), (p, N, a, b, d)
    # In Z/p[Y]/Phi, setting Y=1+T gives T^phi=0.
    rows = [[sum(c//scale*comb(j, i) for j, c in enumerate(row) if j >= i) % p
             for i in range(len(row))] for row in rows]
    if split is not None:
        rows = [[sum(pow(split, j, p)*row[i] for j, row in enumerate(rows)) % p
                 for i in range(len(rows[0]))]]
    lead = ell*p**(b-1)
    assert not any(any(row[:lead]) for row in rows), (p, N, a, b, d, ell)
    actual = tuple(row[lead] for row in rows)
    assert any(actual), (p, N, a, b, d, ell)
    assert actual == predicted(p, N, b, d, split, ell), (p, N, a, b, d, ell)


def tower_stability(p, N, a, target_depth):
    """Compare exact pure/tame folds after relabeling by X->X^(p^-a)."""
    h = 0
    while p**(h+1) <= N:
        h += 1
    modulus = p**target_depth

    def table(level):
        row = [0]*N  # omit the constant p^(h+level) in the stability comparison
        inverse = pow(p**level, -1, N)
        for k in range(1, N*p**level+1):
            i = inverse*k % N
            row[i] = (row[i]+unit_coeff(k, p, h+level, modulus)) % modulus
        return row

    assert target_depth <= h+2*a+2
    assert table(a) == table(a+1), (p, N, a, target_depth)


def main():
    cases = [
        (3, 1, 5, 1, 1, None),
        (3, 25, 5, 1, 1, None),
        (3, 25, 5, 5, 1, None),
        (3, 13, 4, 13, 1, None),
        (5, 9, 3, 3, 1, None),
        (7, 9, 2, 3, 1, 2),
        (11, 3, 2, 3, 2, None),
        (59, 29, 1, 29, 3, 4),
    ]
    total = 0
    for p, N, a, d, ell, split in cases:
        for b in range(1, a+1):
            check(p, N, a, b, d, ell, split)
            total += 1
    for p, N, a, D in [(3, 1, 4, 10), (3, 25, 3, 10), (5, 9, 3, 9), (11, 3, 2, 6)]:
        tower_stability(p, N, a, D)
    print(f"PASS: {total} direct cyclotomic comparisons and 4 high-digit tower folds")


if __name__ == "__main__":
    main()
