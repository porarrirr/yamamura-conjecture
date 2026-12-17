"""Exhaustive arithmetic control for the auxiliary order filter at m=1333."""
from math import isqrt, lcm


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def order(a, modulus):
    x = 1
    for i in range(1, modulus+1):
        x = (x*a) % modulus
        if x == 1:
            return i
    raise ArithmeticError("expected a unit")


def remainder(a, b, ell):
    a = a.copy()
    inv = pow(b[-1], -1, ell)
    while len(a) >= len(b):
        start = len(a)-len(b)
        scale = a[-1]*inv % ell
        for i, value in enumerate(b):
            a[start+i] = (a[start+i] - scale*value) % ell
        while a and not a[-1]:
            a.pop()
    return a


def common_degree(d, j, ell):
    # GCD of H_j(X)/X and X^d-1 over F_ell.
    a = [pow(i, -1, ell) for i in range(1, j+1)]
    b = [1]
    for digit in bin(d)[2:]:
        square = [0]*(2*len(b)-1)
        for i, x in enumerate(b):
            for k, y in enumerate(b):
                square[i+k] += x*y
        if digit == '1':
            square.insert(0, 0)
        b = remainder([x % ell for x in square], a, ell)
    b[0] = (b[0]-1) % ell
    while b and not b[-1]:
        b.pop()
    while b:
        a, b = b, remainder(a, b, ell)
    return len(a)-1


def main():
    p, q = 31, 43
    assert prime(p) and prime(q)
    m = p*q
    n, d = m*m, p*q*q
    assert n >> (n.bit_length()-3) == 6 and (n//d)**2 < m
    hits = []
    retained = []
    count = 0
    for ell in range(3*m+1, 4*m):
        if not prime(ell):
            continue
        count += 1
        f = lcm(order(ell, p), order(ell, q*q))
        j = n//ell
        if f % 2 != 1 or 2*f >= j:
            continue
        assert f == order(ell, d)
        assert common_degree(d, j, ell) == 0
        g = lcm(order(ell, p), order(ell, q))
        if f == g:
            retained.append((ell, f, j))
            continue
        assert f == q*g
        assert len({pow(ell, g*i, d) for i in range(q)}) == q
        u, b = divmod(j, q)
        length = u+1 if b >= u+1 else u
        start = 1 if b >= u+1 else b+1
        assert length and start+length-1 <= q
        rows = range(start, start+length)
        assert all(len(range(r, j+1, q)) == length for r in rows)
        # Direct row reduction, independent of the Cauchy determinant formula.
        matrix = [[pow(r+q*i, -1, ell) for i in range(length)] for r in rows]
        for i in range(length):
            pivot = next(a for a in range(i, length) if matrix[a][i])
            matrix[pivot], matrix[i] = matrix[i], matrix[pivot]
            inverse = pow(matrix[i][i], -1, ell)
            matrix[i] = [x*inverse % ell for x in matrix[i]]
            for a in range(i+1, length):
                matrix[a] = [(x-matrix[a][i]*y) % ell
                             for x, y in zip(matrix[a], matrix[i])]
        hits.append((ell, f, g, j, length))
    assert [h[0] for h in hits] == [4903, 5209]
    assert retained == [(4783, 105, 371)] and count == 155
    print(count, hits, retained)


if __name__ == "__main__":
    main()
