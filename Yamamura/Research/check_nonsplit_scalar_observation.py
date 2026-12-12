"""Exact controls for nonsplit scalar recovery; Python 3.12 / SymPy 1.14."""
from math import gcd, lcm, prod
from sympy import Poly, cyclotomic_poly, divisors, isprime, symbols

X = symbols("X")
ONE = (1, 0)


def v2(x):
    assert x > 0
    return (x & -x).bit_length() - 1


def exact_row(n, p, expected):
    assert isprime(p) and p > n and p**2 % n == 1 and p % n != 1
    L = lcm(*range(1, n + 1))
    coeffs = [L] + [L // j for j in range(1, n + 1)]
    f = Poly.from_list(coeffs[::-1], X, modulus=p)
    ds = divisors(n)[1:]
    packets = {d: int(Poly(cyclotomic_poly(d, X), X, modulus=p).resultant(f)) % p
               for d in ds}
    assert all(packets.values())
    assert int(Poly.from_list([1] * n, X, modulus=p).resultant(f)) % p == expected

    # Independent evaluation in F_p[w]/(w²-delta).
    delta = next(a for a in range(2, p) if pow(a, (p - 1) // 2, p) == p - 1)

    def mul(x, y):
        a, b = x
        c, d = y
        return (a*c + delta*b*d) % p, (a*d + b*c) % p

    def power(x, e):
        z = ONE
        while e:
            if e & 1:
                z = mul(z, x)
            x = mul(x, x)
            e //= 2
        return z

    M = p*p - 1
    proper_max = [n // q for q in divisors(n)[1:] if isprime(q)]
    for a in range(p):
        z = power((a, 1), M // n)
        if all(power(z, j) != ONE for j in proper_max):
            break
    else:
        raise ArithmeticError("canonical root search exhausted")
    assert power(z, n) == ONE
    direct = {d: ONE for d in ds}
    vals = {}
    x = ONE
    for j in range(1, n):
        x = mul(x, z)
        u = (0, 0)
        for c in reversed(coeffs):
            a, b = mul(u, x)
            u = ((a + c) % p, b)
        assert u != (0, 0)
        vals[j] = u
        ordx = n // gcd(n, j)
        direct[ordx] = mul(direct[ordx], u)
    assert direct == {d: (v, 0) for d, v in packets.items()}

    seen = set()
    visible_sign = invisible_sign = full_recovery = 1
    invisible_orders = set()
    min_bits = 0
    for j in range(1, n):
        if j in seen:
            continue
        orbit = {j, p*j % n}
        inv = {-b % n for b in orbit}
        block = orbit | inv
        seen.update(block)
        h = len(orbit)
        S = M // (p**h - 1)
        weight = ONE
        for b in block:
            weight = mul(weight, vals[b])
        assert weight[1] == 0
        sign = pow(weight[0], (p - 1) // 2, p)
        expect = ONE if sign == 1 else (p - 1, 0)
        ratio = mul(vals[j], power(vals[-j % n], M - 1))
        c = S * (p**(h//2) - 1 if inv == orbit else 1)
        k = 1 + v2(c)
        assert k <= v2(M)
        min_bits = max(min_bits, k)
        assert power(ratio, M >> k) == expect
        assert power(ratio, M >> (k-1)) == ONE
        if k <= 2:
            assert power(power(ratio, M // 4), 2**(2-k)) == expect
            visible_sign = visible_sign * sign % p
        else:
            assert power(ratio, M // 4) == ONE
            invisible_orders.add(n // gcd(n, j))
            invisible_sign = invisible_sign * sign % p
        full_recovery = full_recovery * sign % p
    assert prod(packets.values()) % p == expected
    assert full_recovery == visible_sign * invisible_sign % p == pow(expected, (p - 1)//2, p)
    print(n, p, expected, visible_sign, invisible_sign, min_bits, sorted(invisible_orders), packets)
    return visible_sign, invisible_sign, min_bits, invisible_orders


def abstract_phase_check():
    count = 0
    for p in [3, 5, 7, 11, 13, 17, 19, 23]:
        for f in range(2, 17, 2):
            M = p**f - 1
            for h in divisors(f):
                S = M // (p**h - 1)
                for c in [S] + ([S*(p**(h//2) - 1)] if h % 2 == 0 else []):
                    k = 1 + v2(c)
                    assert k <= v2(M)
                    for x in range(32):
                        assert c*x % (1 << (k-1)) == 0
                        assert c*x % (1 << k) == (x % 2) << (k-1)
                        count += 1
    print("abstract low-bit checks", count)



def dyadic_determinant(n):
    # Multiply A in (Z/8)[X]/(1+X+...+X^(n-1)), directly.
    M = 1 << (n.bit_length() - 1)
    assert 6*M <= 4*n < 7*M
    L = lcm(*range(1, n+1))
    coeff = [(L // max(1, j)) % 8 for j in range(n)]
    coeff[0] = (L + L // n) % 8
    d = n - 1
    mat = [[(coeff[(i-j) % n] - coeff[(d-j) % n]) % 8
            for j in range(d)] for i in range(d)]
    det = 1
    for i in range(d):
        j = next(j for j in range(i, d) if mat[j][i] % 2)
        if j != i:
            mat[j], mat[i] = mat[i], mat[j]
            det = -det
        a = mat[i][i]
        det = det*a % 8
        for j in range(i+1, d):
            b = a*mat[j][i] % 8  # every odd residue is self-inverse mod 8
            if b:
                mat[j][i:] = [(v - b*w) % 8 for v, w in zip(mat[j][i:], mat[i][i:])]
    print("dyadic determinant", n, det)
    assert det == 1


if __name__ == "__main__":
    for n in (25, 49, 441):
        dyadic_determinant(n)
    abstract_phase_check()
    assert exact_row(25, 149, 131) == (1, 148, 3, {5, 25})
    assert exact_row(25, 349, 145) == (1, 1, 3, {5, 25})
    assert exact_row(25, 199, 118) == (198, 1, 2, set())
    assert exact_row(25, 499, 462) == (1, 1, 2, set())
    assert exact_row(441, 7253, 6188) == (1, 7252, 3, {3, 9})
