"""Exact independent determinant check over Z/8."""
def coeffs(n):
    a = 1 << (n.bit_length() - 1)
    c = [0] * n
    c[0] = a % 8
    for k in range(1, n + 1):
        b = k & -k
        c[k % n] = (c[k % n] + (a // b) * pow(k // b, -1, 8)) % 8
    return c

def det8(matrix):
    M = [row[:] for row in matrix]
    d = 1
    for i in range(len(M)):
        j = next(j for j in range(i, len(M)) if M[j][i] % 2)
        if i != j:
            M[i], M[j] = M[j], M[i]
            d = -d
        p = M[i][i]
        d = d * p % 8
        for j in range(i + 1, len(M)):
            c = M[j][i] * p % 8  # odd p is its own inverse
            if c:
                for k in range(i + 1, len(M)):
                    M[j][k] = (M[j][k] - c * M[i][k]) % 8
    return d % 8

def formula(n):
    a = 1 << (n.bit_length() - 1)
    if 4*n < 5*a:
        return 3
    if 2*n < 3*a:
        return 7
    if 4*n < 7*a:
        return 1
    return 5

def main():
    counts = [0] * 4
    for n in range(9, 202, 2):
        c = coeffs(n)
        M = [[(c[(i-j) % n] - c[(n-1-j) % n]) % 8
              for j in range(n-1)] for i in range(n-1)]
        got = det8(M)
        assert got == formula(n), (n, got, formula(n))
        counts[[3, 7, 1, 5].index(got)] += 1
    print('odd n=9..201:', sum(counts),
          'checks; counts R=3,7,1,5:', counts)
    assert [formula(n) for n in (25, 49, 441)] == [1, 1, 1]

if __name__ == '__main__':
    main()
