"""Check the divided-resultant formula and actual square-degree digits."""

from math import lcm

from sympy import Poly, Symbol


def reduced_norm(n, p, depth, constant_shift=0):
    """Compute the full integer resultant of reduced representatives."""
    modulus = p ** (depth + 1)
    denominator = lcm(*range(1, n + 1))
    coefficients = [(denominator + constant_shift) % modulus]
    coefficients.extend((denominator // i) % modulus for i in range(1, n + 1))
    variable = Symbol("x")
    integral = Poly.from_list(coefficients[::-1], variable)
    geometric = Poly.from_list([1] * n, variable)
    # SymPy interchanges the two arguments when the first degree is smaller.
    # Their degree product is even because the geometric degree is n-1.
    resultant = int(geometric.resultant(integral)) % modulus
    lift = pow(-2, p**depth, modulus)
    value = int(integral.eval(lift)) % modulus
    assert pow(lift, n, modulus) == 1 and lift % p == (-2) % p
    return value, resultant, denominator


def band_exponent(n, p):
    power, exponent = 1, 0
    while power * p <= n:
        power *= p
        exponent += 1
    assert exponent > 0 and 2 * power <= n < 3 * power
    return exponent


def normalized_value(n, p, depth):
    """p^e F_n at the integral lift, using only rows visible at this precision."""
    exponent = band_exponent(n, p)
    modulus = p ** (depth + 1)
    stride = p ** max(exponent - depth, 0)
    row_scale = p**exponent // stride
    lift = pow(-2, p**depth, modulus)
    assert n % p and pow(lift, n, modulus) == 1
    step = pow(lift, stride, modulus)
    term, total = 1, p**exponent
    for row in range(1, n // stride + 1):
        term = term * step % modulus
        unit = row
        while unit % p == 0:
            unit //= p
        scale = row_scale // (row // unit)
        total = (total + scale * term * pow(unit, -1, modulus)) % modulus
    return total


def small_controls():
    actual, shifted = 0, 0
    for n, p in [(25, 11), (45, 19), (91, 43), (105, 43), (119, 43)]:
        exponent = band_exponent(n, p)
        for depth in range(1, 4):
            modulus = p ** (depth + 1)
            power = p**depth
            value, resultant, denominator = reduced_norm(n, p, depth)
            coefficient = denominator // (2 * p**exponent) % p
            factor = pow(coefficient, n - 2, p) * n % p
            assert value == denominator // p**exponent * normalized_value(n, p, depth) % modulus
            assert (resultant == 0) == (value == 0)
            if value % power == 0:
                assert resultant % power == 0
                assert (12 * (resultant // power) - factor * (value // power)) % p == 0
            actual += 1
            # Preserve the second-band reduction and force a prescribed
            # divided digit in polynomials with modified constant terms.
            for digit in [0, 1, p - 1]:
                shift = (power * digit - value) % modulus
                assert shift % p == 0
                other_value, other_resultant, _ = reduced_norm(n, p, depth, shift)
                assert other_value == power * digit
                assert other_resultant % power == 0
                assert (12 * (other_resultant // power) - factor * digit) % p == 0
                shifted += 1
    print(f"Whole integer resultants: {actual} actual and {shifted} shifted controls")


def square_degrees():
    for m, p, depth, digit, character in [
        (5, 11, 1, 5, -1),
        (83, 2657, 1, 224, -1),
        (675, 11, 2, 5, -1),
        (1895, 11, 2, 7, 1),
        (324481, 59, 3, 42, 1),
    ]:
        value = normalized_value(m*m, p, depth)
        assert value == digit * p**depth
        assert pow(6 * digit, (p - 1) // 2, p) == character % p
        print(f"m={m}, p={p}, depth={depth}, normalized digit={digit}, character={character:+d}")

    # Compare the shorter integer polynomials at the two even-depth controls.
    for m, degree, expected in [(675, 342, 968), (1895, 245, 484)]:
        n, p, depth = m*m, 11, 2
        stride = p ** (band_exponent(n, p) - depth)
        assert n // stride == degree
        modulus = p ** (depth + 1)
        argument = pow(pow(-2, p**depth, modulus), stride, modulus)
        denominator = lcm(*range(1, degree + 1))
        short_value = (stride * denominator + sum(
            denominator // i * pow(argument, i, modulus) for i in range(1, degree + 1)
        )) % modulus
        assert short_value == expected
        digit = short_value // p**depth
        character = pow(3 * (denominator // (2*p**depth)) * digit, (p-1)//2, p)
        print(f"m={m}, shortened degree={degree}, residue={short_value}, character mod p={character}")


if __name__ == "__main__":
    small_controls()
    square_degrees()
