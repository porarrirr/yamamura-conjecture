"""Finite controls for the Jacobian rank obstruction, Python 3.12+."""

def binary_rem(x, p):
    while x.bit_length() >= p.bit_length():
        x ^= p << (x.bit_length() - p.bit_length())
    return x


def gcd(x, y):
    while y:
        x, y = y, binary_rem(x, y)
    return x


def check(n, modulus):
    # Work in (Z/4)[X]/G for a monic binary G with the given bit mask.
    d = modulus.bit_length() - 1
    M = 1 << (n.bit_length()-1)
    assert 6*M <= 4*n < 7*M and n % 8 == 1

    def mul(x, y):
        v = 0
        while y:
            v ^= x << ((y & -y).bit_length() - 1)
            y &= y-1
        return binary_rem(v, modulus)

    def inv(x):
        assert x
        a, b, v, w = x, modulus, 1, 0
        while a != 1:
            k = a.bit_length() - b.bit_length()
            if k < 0:
                a, b, v, w, k = b, a, w, v, -k
            a ^= b << k
            v ^= w << k
        return binary_rem(v, modulus)

    # No irreducible factor of degree <= d/2.
    t = 2
    for _ in range(d//2):
        t = mul(t, t)
        assert gcd(t ^ 2, modulus) == 1

    # A residue modulo 4 is encoded by its two binary coefficient planes.
    def add(a, b):
        return a[0] ^ b[0], a[1] ^ b[1] ^ (a[0] & b[0])

    def neg(a):
        return a[0], a[0] ^ a[1]

    def shift(a):
        u, v = a[0] << 1, a[1] << 1
        remove = (modulus if u >> d else 0, modulus if v >> d else 0)
        return add((u, v), neg(remove))

    # X^(n+1) lifts X with order n because X^n is 1 mod 2.
    lifts, a = [], (1, 0)
    for _ in range(n):
        lifts.append(a)
        for _ in range(n+1):
            a = shift(a)
    assert a == (1, 0)
    roots = [r for r, _ in lifts]
    assert len(set(roots)) == n and roots[1] == 2

    # Critical values in K/4.  i labels x=zeta^(M/2), not zeta.
    oddpart = lambda j: j // (j & -j)
    coeff = [(j, (M//(j & -j))*pow(oddpart(j), -1, 4) % 4)
             for j in range(1, n+1)]
    h = pow(M//2, -1, n)
    I = range(1, n)
    A = {}
    for i in I:
        s = (0, 0)
        for j, c in coeff:
            for _ in range(c):
                s = add(s, lifts[h*i*j % n])
        assert s == add(lifts[2*i % n], (0, roots[i] ^ roots[3*i % n]))
        A[i] = s

    # Compute the oriented unit logarithms directly from differences
    # modulo 4, dividing by the square (u_i+u_j)^2 before reducing.
    L = [[0]*n for _ in range(n)]
    formula = [[0]*n for _ in range(n)]
    for i in I:
        x = roots[i]
        c = mul(roots[2*i % n] ^ x ^ 1, inv(x ^ 1))
        row = 0
        for j in I:
            if i == j:
                continue
            y = roots[j]
            sub = add(A[i], neg(A[j]))
            sq = add(add(lifts[2*i % n], lifts[2*j % n]), (0, roots[(i+j) % n]))
            err = add(sub, neg(sq))
            assert err[0] == 0
            L[i][j] = mul(err[1], inv(sq[0]))
            row ^= L[i][j]
            if j < i:
                assert L[i][j] ^ L[j][i] == 1
            # Each root v in S contributes (1+v)*x/(x+v) to P(x)
            # when x != v by summing the nonconstant even powers.
            formula[i][j] = mul(c, mul(1 ^ y, inv(x ^ y)))
        # Place the diagonal term of (4), including its sign.
        L[i][i] = row ^ 1

    echelon = {}

    def insert(v):
        # Quotient out constant vectors and use the F_2 basis of k.
        packed = sum((u ^ v[0]) << (d*j) for j, u in enumerate(v))
        while packed:
            pivot = packed.bit_length()
            if pivot not in echelon:
                echelon[pivot] = packed
                return True
            packed ^= echelon[pivot]
        return False

    # {1,j} spans the even subsets, with just one relation modulo complement.
    for j in range(2, n):
        column = [L[i][1] ^ L[i][j] for i in I]
        assert column == [formula[i][1] ^ formula[i][j] ^
                          roots[1] ^ roots[j] for i in I]
        insert(column)
    rank = len(echelon)
    assert rank == n-3
    target = [mul(A[i][1] ^ lifts[2*i % n][1], inv(A[i][0])) for i in I]
    assert target == [roots[i] ^ roots[n-i] for i in I]
    assert insert(target) and len(echelon) == n-2
    print(n, d, (n-1)*(n-2), rank, len(echelon))


if __name__ == "__main__":
    for n, exponents in [(25, (20, 15, 10, 5, 0)),
                         (49, (21, 7, 0)), (441, (42, 7, 0))]:
        check(n, sum(1 << e for e in exponents))
