"""Check shallow singular seeds by their original harmonic sum and by truncation."""

from math import lcm

from sympy import Poly, Symbol, cyclotomic_poly


def floor_log(n, p):
    e, pe = 0, 1
    while pe * p <= n:
        e, pe = e + 1, pe * p
    return e


def constant_free_sum(n, p, depth, *, compressed):
    """Return p^floor_log(n,p) times the constant-free sum at -2, mod p^(depth+1)."""
    e = floor_log(n, p)
    assert depth <= e
    modulus = p ** (depth + 1)
    stride = p ** (e - depth) if compressed else 1
    level = depth if compressed else e
    base = pow(-2, stride, modulus)
    term, total = 1, 0
    powers = [p**i for i in range(level + 1)]
    inverse = {}
    for j in range(1, n // stride + 1):
        term = term * base % modulus
        unit, v = j, 0
        while unit % p == 0:
            unit //= p
            v += 1
        if level - v > depth:
            continue
        unit %= modulus
        if unit not in inverse:
            inverse[unit] = pow(unit, -1, modulus)
        total = (total + powers[level - v] * inverse[unit] * term) % modulus
    return total


def reduced_polynomial(conductor, precision, degree=3025, p=11):
    """Return 11^3 F_3025 in the monic cyclotomic quotient over Z/11^precision."""
    x = Symbol("x")
    factor = [int(c) for c in reversed(Poly(cyclotomic_poly(conductor, x), x).all_coeffs())]
    size = len(factor) - 1
    modulus = p**precision
    coefficients = [0] * conductor
    normalizer = p**floor_log(degree, p)
    coefficients[0] = normalizer % modulus
    for k in range(1, degree + 1):
        unit, numerator = k, normalizer
        while unit % p == 0:
            unit //= p
            numerator //= p
        index = k % conductor
        coefficients[index] = (coefficients[index] + numerator * pow(unit, -1, modulus)) % modulus
    for i in range(conductor - 1, size - 1, -1):
        leading = coefficients[i]
        if leading:
            for j, value in enumerate(factor[:-1]):
                if value:
                    coefficients[i - size + j] = (coefficients[i - size + j] - leading * value) % modulus
    return factor, coefficients[:size]


def multiplication_norm(factor, column, p, precision):
    """Compute the determinant over Z/p^precision by pivoting on lowest valuation."""
    size = len(column)
    modulus = p**precision
    columns = []
    for _ in range(size):
        columns.append(column)
        high = column[-1]
        column = [((column[i-1] if i else 0) - high*factor[i]) % modulus for i in range(size)]
    matrix = [list(row) for row in zip(*columns)]

    def valuation(value):
        if not value:
            return precision
        v = 0
        while not value % p:
            value //= p
            v += 1
        return v

    det = 1
    for i in range(size):
        j = min(range(i, size), key=lambda index: valuation(matrix[index][i]))
        if i != j:
            matrix[i], matrix[j] = matrix[j], matrix[i]
            det = -det
        pivot = matrix[i][i]
        v = valuation(pivot)
        if v == precision:
            return 0
        pv = p**v
        divisor = modulus // pv
        inverse = pow(pivot // pv, -1, divisor)
        det = det * pivot % modulus
        for row in matrix[i+1:]:
            multiple = row[i] // pv * inverse % divisor
            if multiple:
                row[i:] = [(v - multiple*w) % modulus for v, w in zip(row[i:], matrix[i][i:])]
    return det


def degree_3025_conductors():
    x = Symbol("x")
    p = 11
    product_unit = 1
    for conductor in [5, 11, 25, 55, 121, 275, 605, 3025]:
        depth, digit = {5: (1, 8), 55: (10, 1), 605: (110, 1)}.get(conductor, (0, 0))
        factor, col = reduced_polynomial(conductor, depth + 1)
        if depth:
            assert multiplication_norm(factor, col, p, depth + 1) == digit * p**depth
            product_unit = product_unit * digit % p
        else:
            f = Poly.from_list(factor[::-1], x, modulus=p)
            b = Poly.from_list(col[::-1], x, modulus=p)
            residue = int(f.resultant(b)) % p
            assert residue != 0
            product_unit = product_unit * residue % p
    # Using 11^3 F gives c=1/2 mod 11 and the divided digit of the seed is 4.
    c = pow(2, -1, p)
    expected = 4 * pow(c, 3025 - 121, p) * 25 * pow(-2, 48, p) * pow(3*c, -1, p) % p
    assert product_unit == expected == 7
    print("degree 3025: depths 1, 10, 110 at conductors 5, 55, 605; total 121 and unit 7")


def run():
    p = 11
    assert (lcm(*range(1, 26)) // p) % p != 0
    seed = sum((lcm(*range(1, 26)) // k) * (-2) ** k for k in range(1, 26))
    assert seed == -23630974597488192 and seed % (p*p) == 11
    for root, depth, digit in [(205, 2, 3), (1975, 3, 7)]:
        n = root * root
        e = floor_log(n, p)
        assert root % p and 2 * p**e <= n < 3 * p**e and pow(-2, n, p) == 1
        direct = constant_free_sum(n, p, depth, compressed=False)
        short = constant_free_sum(n, p, depth, compressed=True)
        assert direct == short == digit * p**depth
        print(f"root {root}, degree {n}, e={e}, depth={depth}, digit={digit}")
        for a in [1, 2, 6]:
            inflated = p**a * n
            top = floor_log(inflated, p)
            value = (p**top + constant_free_sum(inflated, p, depth, compressed=True))
            assert value % (p ** (depth + 1)) == direct
    seed_denom = lcm(*range(1, 348))
    seed_value = sum((seed_denom // k) * (-2)**k for k in range(1, 348))
    assert seed_value % p**3 == 8*p**2 and (seed_denom // (2*p**2)) % p == 5
    normalized_unit = 6*3 % p
    cleared_unit = 3*5*8 % p
    assert cleared_unit == 5**2 * normalized_unit % p == 10
    assert pow(normalized_unit, (p - 1)//2, p) == p - 1
    m = 1975 * 11**3
    n = m*m
    leading_power = 1 << (n.bit_length() - 1)
    assert m == 2628725 and 3 * leading_power <= 2*n and 4*n < 7*leading_power
    ell = 313
    e = floor_log(n, ell)
    assert 2 * ell**e <= n < 3 * ell**e
    assert pow(3 * (pow(2, n, ell) + 1), (ell - 1)//2, ell) == ell - 1
    print(f"Q3 control {m} has another second-band witness at {ell}")


if __name__ == "__main__":
    run()
    degree_3025_conductors()
