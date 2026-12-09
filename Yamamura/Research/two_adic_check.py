"""Independent modular determinant check for the dyadic square-class formula."""
import math
import sys


def predicted(n):
    q = 1 << (n.bit_length() - 1)
    assert n >= 9 and n % 2 == 1
    return (3, 7, 1, 5)[4 * (n - q) // q]


def direct(n):
    q = 1 << (n.bit_length() - 1)
    col = [0] * n
    col[0] = q % 8
    for k in range(1, n + 1):
        v = k & -k
        col[k % n] = (col[k % n] + (q // v) * pow(k // v, -1, 8)) % 8
    mat = [
        [(col[(i-j) % n] - col[(n-1-j) % n]) % 8 for j in range(n-1)]
        for i in range(n-1)
    ]
    det = 1
    for i in range(n-1):
        j = next(j for j in range(i, n-1) if mat[j][i] % 2)
        if j != i:
            mat[i], mat[j] = mat[j], mat[i]
            det = -det
        v = mat[i][i]
        det = det * v % 8
        inv = pow(v, -1, 8)
        for k in range(i+1, n-1):
            c = mat[k][i] * inv % 8
            if c:
                for h in range(i+1, n-1):
                    mat[k][h] = (mat[k][h] - c * mat[i][h]) % 8
    return det % 8


if __name__ == "__main__":
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 129
    count = [0]*4
    sq = [0]*4
    for n in range(9, limit+1, 2):
        r = direct(n)
        want = predicted(n)
        assert r == want, (n, r, want)
        q = 1 << (n.bit_length()-1)
        j = 4*(n-q)//q
        count[j] += 1
        if math.isqrt(n)**2 == n:
            sq[j] += 1
    print("checked", sum(count), "counts", count, "square counts", sq)
    N = 1000000
    ns = [n for n in range(9, N+1, 4)]
    ss = [m*m for m in range(3, math.isqrt(N)+1, 2)]
    print("finite illustration", N, "covered",
          sum(n*predicted(n)%8 != 1 for n in ns), len(ns),
          "square", sum(predicted(n) != 1 for n in ss), len(ss))
