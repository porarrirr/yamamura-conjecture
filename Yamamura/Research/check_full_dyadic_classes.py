"""Exact dyadic ranks for critical values of the constant-one truncated log.

The small controls derive all columns from the rational coefficients and
multiply units in (Z/8)[X]/Phi_n. The larger controls compute the secondary
trace matrices on monomials, without constructing the primary rank matrix.
"""
from functools import cache
from math import gcd, prod

from sympy import Poly, Symbol, cyclotomic_poly, divisors, n_order, primitive_root, totient


def reduce_binary(value, modulus):
    while value.bit_length() >= modulus.bit_length():
        value ^= modulus << (value.bit_length() - modulus.bit_length())
    return value


@cache
def binary_cyclotomic(n):
    poly = (1 << n) | 1
    for d in divisors(n)[:-1]:
        divisor = binary_cyclotomic(d)
        quotient = 0
        while poly.bit_length() >= divisor.bit_length():
            shift = poly.bit_length() - divisor.bit_length()
            quotient |= 1 << shift
            poly ^= divisor << shift
        assert poly == 0
        poly = quotient
    return poly


def multiply_binary(a, b, modulus):
    product = 0
    while b:
        bit = b & -b
        product ^= a << (bit.bit_length() - 1)
        b ^= bit
    return reduce_binary(product, modulus)


def add_mod_four(a, b):
    return a[0] ^ b[0], a[1] ^ b[1] ^ (a[0] & b[0])


def scale_mod_four(a, c):
    return [(0, 0), a, (0, a[0]), (a[0], a[1] ^ a[0])][c % 4]


def append_basis(basis, vector):
    while vector:
        i = vector.bit_length() - 1
        if i not in basis:
            basis[i] = vector
            return
        vector ^= basis[i]


def parameters(n):
    k = n.bit_length() - 1
    assert 3 * (1 << k) <= 2*n and 4*n < 7 * (1 << k)
    f = int(n_order(2, n))
    g = int(totient(n)) // f
    inversion_in_frobenius = f % 2 == 0 and pow(2, f//2, n) == n-1
    h = g if inversion_in_frobenius else g//2
    if n % 3:
        subgroup = {s*pow(2, j, n) % n for s in (1, -1) for j in range(f)}
        t = next(i for i in range(1, h+1) if pow(3, i, n) in subgroup)
        real = h - h//t
        pair = 0 if inversion_in_frobenius else real
        unit = pair + int(f % 2 == 1 and t % 2 == 1)
        raw = pair + int(k % 2 == 1 or unit > pair)
    else:
        g_sub = int(totient(n//3)) // int(n_order(2, n//3))
        real = h
        pair = 0 if inversion_in_frobenius else h
        unit = g_sub if inversion_in_frobenius else (g+g_sub)//2
        raw = unit + k % 2
    return f, inversion_in_frobenius, (pair, real, unit, raw)


def orbit_traces(n, degree, real=False):
    """Trace of X^i (or X^i+X^-i in the real algebra) in F2[X]/Phi_n."""
    modulus = binary_cyclotomic(n)
    traces = {}
    for i in range(n):
        if i in traces:
            continue
        orbit = []
        j = i
        endpoints = (i, -i % n) if real else (i,)
        while True:
            orbit.append(j)
            j = 2*j % n
            if j in endpoints:
                break
        assert degree % len(orbit) == 0
        bits = 0
        if degree // len(orbit) % 2:
            for j in orbit:
                bits ^= 1 << j
                if real:
                    bits ^= 1 << (-j % n)
        residue = reduce_binary(bits, modulus)
        for j in orbit:
            traces[j] = residue
            if real:
                traces[-j % n] = residue
    return traces


def direct_rank(n):
    """Eliminate the normalized and raw squareclasses using the original F_n."""
    f, _, (_, _, unit_expected, raw_expected) = parameters(n)
    trace = orbit_traces(n, f)
    k = n.bit_length()-1
    M = 1 << k
    modulus = binary_cyclotomic(n)
    d = modulus.bit_length()-1
    x = Symbol("X")
    coeffs = Poly(cyclotomic_poly(n, x), x).all_coeffs()[1:][::-1]
    tail = (sum((int(c)%2) << j for j, c in enumerate(coeffs)),
            sum(((int(c)%4)//2) << j for j, c in enumerate(coeffs)))
    mask = (1 << d)-1
    powers = [(1, 0)]
    for _ in range(n):
        lo, hi = powers[-1]
        leading = (lo >> (d-1)) + 2*(hi >> (d-1))
        powers.append(add_mod_four(((lo << 1) & mask, (hi << 1) & mask),
                                   scale_mod_four(tail, -leading)))
    assert powers[n] == powers[0]
    terms = []
    for j in range(1, n+1):
        v = (j & -j).bit_length()-1
        coefficient = (1 << (k-v)) * pow(j >> v, -1, 8) % 8
        if j != M and coefficient:
            assert coefficient % 2 == 0
            terms.append((j-M, coefficient//2))
    assert M % 8 == 0  # The constant term is included and vanishes mod 8.
    primary, unit, raw = {}, {}, {}
    for i in range(1, n):
        column = (0, 0)
        for exponent, coefficient in terms:
            column = add_mod_four(column, scale_mod_four(powers[i*exponent % n], coefficient))
        parity = k % 2
        while column[0]:
            pivot = column[0].bit_length()-1
            if pivot not in primary:
                primary[pivot] = column, parity
                break
            other, other_parity = primary[pivot]
            # (1+2a)(1+2b)=1+2(a+b+2ab). Both units retain the true carries.
            cross = multiply_binary(column[0], other[0], modulus)
            lo, hi = add_mod_four(column, other)
            column = lo, hi ^ cross
            parity ^= other_parity
        else:
            traced = 0
            bits = column[1]
            while bits:
                bit = bits & -bits
                traced ^= trace[bit.bit_length()-1]
                bits ^= bit
            append_basis(unit, traced)
            append_basis(raw, traced | (parity << d))
    assert len(primary) == d//2
    assert (len(unit), len(raw)) == (unit_expected, raw_expected)
    print(n, "direct normalized/raw", len(primary)+len(unit), len(primary)+len(raw))


def secondary_ranks(n):
    f, c, (pair_expected, real_expected, _, _) = parameters(n)
    trace = orbit_traces(n, f)
    real_trace = orbit_traces(n, f//2 if c else f, real=True)
    pair, real = {}, {}
    for i in range(1, n):
        append_basis(pair, trace[2*i % n] ^ trace[-2*i % n] ^
                     trace[3*i % n] ^ trace[-3*i % n])
        append_basis(real, real_trace[4*i % n] ^ real_trace[3*i % n])
    assert (len(pair), len(real)) == (pair_expected, real_expected)
    print(n, "inverse pairs at 2 in K/K+", len(pair), len(real))


def primitive_power_trace(order, exponent):
    """Sum powers of all primitive roots in F2[X]/Phi_order."""
    bits = 0
    for index in range(order):
        if gcd(index, order) == 1:
            bits ^= 1 << (exponent * index % order)
    result = reduce_binary(bits, binary_cyclotomic(order))
    assert result in (0, 1)
    return result


def conductor_orientations(q, complement_root, expected):
    n = (q * complement_root)**2
    M = 1 << (n.bit_length()-1)
    assert 6*M <= 4*n < 7*M and gcd(q, complement_root) == 1
    g = int(primitive_root(q))
    h = len({sign*pow(2, i, q) % q for sign in (1, -1)
             for i in range(int(n_order(2, q)))})
    index = (q-1)//h
    degree = index & -index
    kernel = {pow(g, degree*i, q) for i in range((q-1)//degree)}
    periods = {a: sum(1 << (a*k % q) for k in kernel) for a in range(1, q)}
    for exponent in (3, 4):
        fibre = sum(1 << (exponent*k % q) for k in range(q))
        assert reduce_binary(fibre, binary_cyclotomic(q)) == 0

    choices = {0}
    selected = 0
    for t0 in divisors(complement_root**2):
        t = int(t0)
        a4, a3 = (primitive_power_trace(t, k) for k in (4, 3))
        translated = []
        for j in range(degree):
            a = pow(g, j, q)
            translated.append(a4*periods[a] ^ a3*periods[3*a % q])
        choices = {word ^ addition for word in choices for addition in translated}
        twist = complement_root > 1 and t == (3 if complement_root % 3 == 0 else 1)
        selected ^= translated[int(twist) % degree]

    def orbit_rank(word):
        basis = {}
        for _ in range(degree):
            append_basis(basis, word)
            word = sum(1 << (i*g % q) for i in range(1, q) if word & (1 << i))
        return len(basis)

    assert orbit_rank(selected) == max(map(orbit_rank, choices)) == expected
    print(n, "maximum rank after grouping all conductors divisible by", q, expected)


def split_prime_control():
    n, p, z = 441, 3529, 256
    assert all(p % d for d in range(2, 60)) and int(n_order(z, p)) == n
    negative = set()
    values = {}
    for i in range(1, n):
        y = pow(z, i, p)
        value = (1 + sum(pow(y, j, p) * pow(j, -1, p) for j in range(1, n+1))) % p
        assert value
        values[i] = value
        if pow(value, (p-1)//2, p) == p-1:
            negative.add(i)
    counts = {d: sum(n//gcd(i, n) == d for i in negative) for d in divisors(n) if d > 1}
    contrast = sum((i in negative) != (n-i in negative) for i in range(1, (n+1)//2))
    assert contrast == 114 and list(counts.values()) == [2, 4, 4, 8, 24, 16, 42, 136]
    print(n, "split prime", p, "contrasting pairs", contrast, "negative counts", counts)
    expected = prod(value for i, value in values.items() if (n//gcd(i, n)) % 7 == 0) % p
    for rotated_order in (0, 7, 21):
        packets = [1, 1, 1]
        for i, value in values.items():
            order = n//gcd(i, n)
            if order % 7:
                continue
            a = (i * pow(9, -1, 49)) % 49
            if a % 7 == 0:
                a //= 7
            if order == rotated_order:
                a *= 3
            a %= 7
            pair = min(a, 7-a) - 1
            packets[pair] = packets[pair] * value % p
        assert prod(packets) % p == expected
    print(n, "7-bearing conductor product at", p, expected)


if __name__ == "__main__":
    for root in (5, 7, 21, 29, 41, 57):
        direct_rank(root**2)
    for root in (5, 7, 21, 29, 41, 57, 81, 119, 161, 223, 233):
        secondary_ranks(root**2)
    q = 113
    two_group = {pow(2, i, q) for i in range(int(n_order(2, q)))}
    assert len(two_group) == 28 and q-1 in two_group
    assert 3 not in two_group and 9 not in two_group and 81 in two_group
    m, p = 1284245, 223
    n = m*m
    power = p
    while power*p <= n:
        power *= p
    assert m % q == 0 and 3 * (1 << (n.bit_length()-1)) <= 2*n
    assert 4*n < 7 * (1 << (n.bit_length()-1)) and 2*power <= n < 3*power
    assert pow(3*(pow(2, n, p)+1), (p-1)//2, p) == p-1
    for complement, expected in [(1, 3), (23, 2), (33, 3)]:
        conductor_orientations(q, complement, expected)
    split_prime_control()
