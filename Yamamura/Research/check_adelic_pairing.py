"""Exact controls for the two adelic pairing notes. Standard library only."""

from fractions import Fraction
from itertools import product
from math import factorial, gcd, isqrt, lcm


def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p) + 1))


def evaluate(a, z, m):
    y = 0
    for c in reversed(a):
        y = (y * z + c) % m
    return y


def derivative(a):
    return [i * a[i] for i in range(1, len(a))]


def multiply(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return c


def add(a, b, scale=1):
    c = list(a) + [0] * max(0, len(b) - len(a))
    for i, y in enumerate(b):
        c[i] += scale * y
    return c


def residue(a, n, u=1):
    """Remainder of a(X^u) modulo G_n."""
    t = [0] * n
    for j, x in enumerate(a):
        t[j * u % n] += x
    return [x - t[-1] for x in t[:-1]]


def determinant(rows):
    """Fraction-free elimination."""
    a = [row[:] for row in rows]
    sign, prev = 1, 1
    for j in range(len(a)-1):
        if not a[j][j]:
            i = next((i for i in range(j+1, len(a)) if a[i][j]), None)
            if i is None:
                return 0
            a[j], a[i] = a[i], a[j]
            sign *= -1
        for i in range(j+1, len(a)):
            for h in range(j+1, len(a)):
                x = a[i][h]*a[j][j] - a[i][j]*a[j][h]
                a[i][h], rem = divmod(x, prev)
                assert not rem
        prev = a[j][j]
    return sign*a[-1][-1]


def mult_matrix(a, q, d):
    """Transpose of multiplication by a in Z[X]/Phi_d for d=q or q^2."""
    step = d//q
    m = d-step
    rows = []
    for i in range(m):
        c = [0]*d
        for j, x in enumerate(a):
            c[(i+j) % d] += x
        rows.append([c[j] - c[m+j % step] for j in range(m)])
    return rows


def square_model(q, u, H):
    n = q*q
    L = lcm(*range(1, n+1))
    D = 1
    F = residue([0], n)
    for p in range(2, n):
        if not prime(p):
            continue
        if p**3 <= n**2:
            target = residue([1], n)
        elif 2*p > n:
            target = residue([0]*(p*pow(1+u, -1, n) % n) + [1], n)
        else:
            continue
        diff = add(target, F, -1)
        F = add(F, [(x * pow(D, -1, p)) % p for x in diff], D)
        D *= p
    b = add(F, [5*H + int(q == 7 and u == 1), 1, 2], D)
    R = residue(multiply(b, residue(b, n, u)), n)
    T = add(R, multiply([L-R[0], L//n], [1]*n))
    assert T[0] == L and T[n] == L//n and residue(T, n) == R
    for p in range(n//2+1, n):
        if prime(p):
            assert all(x % p == 0 for x in add(R, residue([0]*p+[1], n), -1))
    matrix = mult_matrix(b, q, n)
    M = determinant(matrix)
    low = determinant(mult_matrix(b, q, q))
    assert M > 1 and isqrt(M)**2 != M and gcd(M, low) == 1
    assert gcd(M, factorial(20)) == 1  # exp(sqrt(7)) < 20
    assert gcd(M, determinant([row[1:] for row in matrix[1:]])) == 1
    assert gcd(M, determinant(mult_matrix(derivative(T), q, n))) == 1
    assert determinant(mult_matrix(T, q, n)) == M*M
    assert determinant(mult_matrix(T, q, q)) == low*low
    return M.bit_length()


def lift_and_interpolate(q, u, k):
    n = q*q
    L = lcm(*range(1, n+1))
    A = [L] + [L//j for j in range(1, n+1)]
    C = 1 - L//n
    target = residue(add(A, [C]), n)
    a = 2*k
    f = factorial(k)
    while f % q == 0:
        f //= q
        a += 1

    def norm_pair(b):
        return residue(multiply(b, residue(b, n, u)), n)

    b = residue([1], n)
    for j in range(1, a):
        diff = add(target, norm_pair(b), -1)
        assert all(x % (q**j) == 0 for x in diff)
        err = [x // (q**j) for x in diff]
        h = [0] * (n-1)
        for i in range(q):
            h = add(h, residue(err, n, pow(u, i, n)), (-1)**i)
        b = add(b, [(x * pow(2, -1, q)) % q for x in h], q**j)

    # Add independent first-band congruences and an arbitrary box point.
    D = q**a
    for p in range(n//2+1, n):
        if prime(p) and p != q:
            e = p * pow(1+u, -1, n) % n
            diff = add(residue([0]*e + [1], n), b, -1)
            b = add(b, [(x * pow(D, -1, p)) % p for x in diff], D)
            D *= p
    b = add(b, [501, 37, 28], D)
    R = norm_pair(b)
    for p in range(n//2+1, n):
        if prime(p) and p != q:
            assert all(x % p == 0 for x in add(R, residue([0]*p+[1], n), -1))

    d = add(R, target, -1)
    assert all(x % q**a == 0 for x in d)
    G = [1] * n
    T = add(R, multiply([L - R[0], L//n], G))
    assert residue(T, n) == R and T[0] == L and T[n] == L//n
    assert any(residue(derivative(T), n))
    B = add(A, [C])
    step = [-1] + [0]*(n-1) + [1]
    for j, x in enumerate(d):
        c = Fraction(x)
        basis = [0]*j + [1]
        for h in range(k+1):
            assert c.denominator == 1
            B = add(B, basis, int(c))
            c *= Fraction(-j - h*n, (h+1)*n)
            basis = multiply(basis, step)
    correction = [L - B[0]] + [0]*k + [L//n]
    for _ in range(k+1):
        correction = multiply(correction, G)
    B = add(B, correction)
    assert len(B) == (k+1)*n+1 and B[0] == L and B[-1] == L//n
    assert residue(B, n) == R
    diff = add(B, A, -1)
    for _ in range(k):
        diff = derivative(diff)
        assert not any(residue(diff, n))


def relative_rank(q):
    n = q*q
    M = 1 << (n.bit_length()-1)
    assert 3*M < 2*n and 4*n < 7*M
    L = lcm(*range(1, n+1))
    A = [L % 4] + [L//i % 4 for i in range(1, n+1)]

    def upper(a):
        # Work mod Phi_n, using all q translates in each residue class.
        b = [0]*n
        for j, x in enumerate(a):
            b[j % n] += x
        return [b[i]-b[n-q+i%q] for i in range(n-q)]

    # Divide by X^(2M) in F_2[X]/Phi_n to obtain lambda.
    diff = upper(add(multiply(A, A), residue(A, n, 2), -1))
    assert all(x % 2 == 0 for x in diff)
    digit = upper([0]*((-2*M) % n) + [x//2 for x in diff])
    expected = upper(add(add([(L//M-1)//2], [0]*M+[1]), [0]*(n-M)+[1]))
    assert all(x % 2 == 0 for x in add(digit, expected, -1))
    pivots = {}
    for h in range(1, n):
        if h % q == 0:
            continue
        row = upper(residue(digit, n, h))
        v = sum(1 << i for i, x in enumerate(row) if i % q and x % 2)
        while v:
            i = v.bit_length()
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    assert len(pivots) == (q-1)**2//2
    return len(pivots)


def split_controls():
    """Check the CRT packing maps and row normalization in every component."""
    cases = 0
    for q in (3, 5, 7):
        n = q*q
        p = next(i for i in range(2*n+1, 10000, 2*n) if prime(i))
        G = [i for i in range(1, n) if i % q]
        z = next(w for w in range(2, p) if pow(w, n, p) == 1 and pow(w, q, p) != 1)
        z = pow(z, p**4, p**5)
        for u, depth, e in product((1, q+1), (1, 2), range(1, 6)):
            m = p**e
            # b(X) = X-z+p^depth, a local test only.
            def b(i):
                return (pow(z, i, m)-z+p**depth) % m

            reference = None
            for g in G:
                weights = {i: b(g*i)*b(g*i*u) % m for i in G}
                alive = [i for i in G if weights[i]]
                lost = (int(2*depth >= e) if u == 1 else 2*int(depth >= e))
                assert len(G)-len(alive) == lost
                groups = [[i for i in alive if i % q == j] for j in range(1, q)]
                groups.sort(key=len)
                shape = list(map(len, groups))
                if reference is None:
                    reference = shape
                assert shape == reference
                # Apply sparse maps on the three legs of the packed template.
                reconstructed = {}
                for group in groups:
                    for i in group:
                        x = weights[i]
                        reconstructed[i % q, i, i] = x
                        while x % p == 0:
                            x //= p
                        assert (x * pow(x, -1, p)) % p == 1
                assert reconstructed == {(i % q, i, i): w for i, w in weights.items() if w}
                cases += 1
    return cases


def sieve_controls():
    """Full residue boxes at q=3. Test the local event by a resultant gcd."""
    def gcd_degree(a, b, p):
        while b:
            while len(a) >= len(b):
                s = a[-1] * pow(b[-1], -1, p)
                a = [x % p for x in add(a, [0]*(len(a)-len(b))+b, -s)]
                while a and not a[-1]:
                    a.pop()
            a, b = b, a
        return len(a)-1

    total = 0
    for p in (5, 7, 17, 19):
        f = next(i for i in range(1, 7) if pow(p, i, 9) == 1)
        hits = 0
        for t, s, r in product(range(p), repeat=3):
            d = gcd_degree([1, 0, 0, 1, 0, 0, 1], [t, s, r, 1], p)
            assert d % f == 0
            hits += d > 0
        assert hits * f * p**min(f, 3) <= 6 * p**3
        total += p**3
    return total


if __name__ == "__main__":
    for q, H in ((3, 180), (5, 71706), (7, 110470511)):
        print("square model q, upper b norm bits:", q,
              [square_model(q, u, H) for u in (1, q+1)])
    for q in (3, 5, 7):
        for u, k in product((1, q+1), (1, 2, 3)):
            lift_and_interpolate(q, u, k)
    print("integral interpolation and first band: 18 cases")
    print("local tensor components:", split_controls())
    print("complete sieve box points:", sieve_controls())
    print("relative dyadic ranks:", [(q, relative_rank(q)) for q in (5, 7, 29, 41)])
