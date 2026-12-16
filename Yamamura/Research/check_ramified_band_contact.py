"""Check shallow singular seeds by their original harmonic sum and by truncation."""

from math import lcm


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
