"""Check global norm classes and local depths at two split primes for n = 441."""
from math import gcd, isqrt, prod


def evaluate(coefficients, x, p):
    value = 0
    for coefficient in reversed(coefficients):
        value = (value * x + coefficient) % p
    return value


def harmonic_values(n, z, modulus):
    roots = [pow(z, j, modulus) for j in range(n)]
    coefficients = [1] + [pow(k, -1, modulus) for k in range(1, n + 1)]
    return roots, coefficients, [evaluate(coefficients, root, modulus) for root in roots]


def relative_products(actual, pivot, entries, units, modulus):
    n = len(actual)
    products = {a: 1 for a in units[pivot]}
    for d, base in entries:
        relative_norms = {
            a: prod(actual[(n // d) * j] for j in units[d] if j % base == a) % modulus
            for a in units[base]
        }
        for a in units[pivot]:
            products[a] = products[a] * relative_norms[a % base] % modulus
    return products


def check_depth(n, assigned, units):
    p = 883
    modulus = p**3
    z = pow(4, p**2, modulus)
    assert all(p % k for k in range(2, isqrt(p) + 1))
    assert z % p == 4 and pow(z, n, modulus) == 1
    assert all(pow(z, n // q, p) != 1 for q in (3, 7))
    _, _, actual = harmonic_values(n, z, modulus)
    mimic = actual.copy()
    for pivot, entries in assigned.items():
        products = relative_products(actual, pivot, entries, units, modulus)
        for a in units[pivot]:
            j = (n // pivot) * a
            conjugate = products[-a % pivot]
            # Cancelling the two intermediate inverses also works at their poles.
            denominator = conjugate - products[a]
            mimic[j] = (actual[j] - actual[-j]) * conjugate * pow(denominator, -1, modulus) % modulus
    actual_norm, mimic_norm = (prod(values[1:]) % modulus for values in (actual, mimic))
    assert actual_norm % p**2 == p * 754 and mimic_norm == p**2 * 872
    for values, contacts in [(actual, {202: (441, 834)}),
                             (mimic, {202: (441, 834), 245: (9, 183)})]:
        observed = {j: (n // gcd(n, j), values[j] // p % p)
                    for j in range(1, n) if values[j] % p == 0}
        assert observed == contacts
    assert all((mimic[j] - mimic[-j]) % modulus == (actual[j] - actual[-j]) % modulus
               for j in range(1, n))
    print(f"p={p}, full norm valuations 1 and 2, divided units 754 and 872 modulo {p}")


def check():
    n, p, z = 441, 15877, 68
    assert all(p % k for k in range(2, isqrt(p) + 1))
    assert pow(z, n, p) == 1 and all(pow(z, n // q, p) != 1 for q in (3, 7))
    roots, harmonic, actual = harmonic_values(n, z, p)
    assert all(actual[1:])

    # Assign every nonpivot to its least prime and its full power at d.
    assigned = {9: [(3, 3), (21, 3), (63, 9), (147, 3), (441, 9)],
                49: [(7, 7)]}
    conductors = {d for d in range(2, n + 1) if n % d == 0}
    assert set(assigned) | {d for entries in assigned.values() for d, _ in entries} == conductors
    units = {d: [a for a in range(1, d) if gcd(a, d) == 1] for d in conductors}
    norms = {d: prod(actual[(n // d) * a] for a in units[d]) % p for d in conductors}
    mimic = actual.copy()
    square_root = 1
    for pivot, entries in assigned.items():
        for d, base in entries:
            square_root = square_root * pow(norms[d], (1 - pivot // base) // 2, p) % p
        products = relative_products(actual, pivot, entries, units, p)
        # Both pivot inverses are already nonreal at this prime, so take s = 0.
        beta = {a: pow(products[a], -1, p) for a in units[pivot]}
        for a in units[pivot]:
            j = (n // pivot) * a
            scale = (actual[j] - actual[-j]) * pow(beta[a] - beta[-a % pivot], -1, p) % p
            assert scale
            mimic[j] = scale * beta[a] % p
            if a < pivot - a:
                square_root = square_root * scale % p

    nonpivots = [j for j in range(1, n) if n // gcd(j, n) not in assigned]
    assert len(nonpivots) == 392
    assert all(mimic[j] == actual[j] for j in nonpivots)
    assert all((mimic[j] - mimic[-j]) % p == (actual[j] - actual[-j]) % p
               for j in range(1, n))
    actual_norm = prod(actual[1:]) % p
    mimic_norm = prod(mimic[1:]) % p
    assert (actual_norm, mimic_norm, square_root) == (2909, 15860, 12737)
    assert pow(actual_norm, (p - 1) // 2, p) == p - 1
    assert square_root**2 % p == mimic_norm

    # Fix both endpoints. The coefficient at zero modulo X^n - 1 is 1 + 1/n.
    mimic[0] = (n + 1 - sum(mimic[1:])) % p
    inverse_n = pow(n, -1, p)
    coefficients = [1] + [
        inverse_n * sum(mimic[j] * roots[-k * j % n] for j in range(n)) % p
        for k in range(1, n)
    ] + [inverse_n]
    assert [evaluate(coefficients, root, p) for root in roots] == mimic
    assert all((coefficients[k] - coefficients[n - k]) % p == (harmonic[k] - harmonic[n - k]) % p
               for k in range(1, n))
    derivative = evaluate([k * coefficients[k] for k in range(1, n + 1)], z, p)
    assert derivative == 2173 and evaluate([1] * n, z, p) == 0

    # Take one representative of each inverse pair to evaluate the real norms.
    sine_norm = prod((actual[j] - actual[-j]) * pow(roots[j] - roots[-j], -1, p) % p
                     for j in range(1, (n + 1) // 2)) % p
    assert sine_norm == 11955
    for values, phase_norm in [(actual, 3123), (mimic, 14757)]:
        phase = prod((1 - values[j] * pow(values[-j], -1, p)) % p for j in range(1, n)) % p
        assert phase == phase_norm and prod(values[1:]) * phase % p == n * sine_norm**2 % p

    # The norm of 3 - zeta_9 is Phi_9(3) = 757. Reimpose the same inverse differences.
    order_nine = [(n // 9) * a for a in units[9]]
    raw = {j: (3 - roots[j]) * mimic[j] % p for j in order_nine}
    singleton = mimic.copy()
    singleton_root = square_root
    for j in order_nine:
        scale = (actual[j] - actual[-j]) * pow(raw[j] - raw[n - j], -1, p) % p
        singleton[j] = scale * raw[j] % p
        if j < n - j:
            singleton_root = singleton_root * scale % p
    singleton_norm = prod(singleton[1:]) % p
    assert singleton_norm == 13996 and pow(singleton_norm, (p - 1) // 2, p) == p - 1
    assert singleton_root == 3401 and singleton_norm == (3**6 + 3**3 + 1) * singleton_root**2 % p
    assert all((singleton[j] - singleton[-j]) % p == (actual[j] - actual[-j]) % p
               for j in range(1, n))
    assert all(singleton[j] == actual[j] for j in nonpivots)
    print(f"n={n}, p={p}, primitive root={z}")
    print(f"{n-1} inverse differences, {len(nonpivots)} nonpivot values, both endpoints")
    print(f"full norms {actual_norm}, {mimic_norm}, square root {square_root}")
    print(f"phase norms 3123, 14757, derivatives at the primitive root 0, {derivative}")
    print(f"norm in class [757] is {singleton_norm} = 757 * {singleton_root}^2 modulo {p}")
    check_depth(n, assigned, units)


if __name__ == "__main__":
    check()
