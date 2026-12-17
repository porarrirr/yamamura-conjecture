"""Exact finite controls for inverse-towers.md using standard Python."""

from math import gcd, prod


def jacobi(a, b):
    assert b > 0 and b % 2 == 1
    a %= b
    sign = 1
    while a:
        while not a % 2:
            a //= 2
            if b % 8 in (3, 5):
                sign *= -1
        if a % 4 == b % 4 == 3:
            sign *= -1
        a, b = b % a, a
    return sign if b == 1 else 0


def inverse_sign(n, k):
    return 1 if k == 1 or 2 * pow(n, -1, k) <= k else -1


def geometric(h, i):
    return (1 - (-2**h)**i) // (1 + 2**h)


def repunit(n):
    return (1 + 2**n) // 3


def factors(d):
    result = []
    k = 2
    while k * k <= d:
        while not d % k:
            result.append(k)
            d //= k
        k += 1
    if d > 1:
        result.append(d)
    return result


def divisors(primes):
    return [prod(q for i, q in enumerate(primes) if mask >> i & 1)
            for mask in range(1 << len(primes))]


def primitive_value(primes):
    # Direct evaluation of Phi_d(-2) by the cyclotomic product.
    top = bottom = 1
    for mask, e in enumerate(divisors(primes)):
        if (len(primes) - mask.bit_count()) % 2:
            bottom *= 1 + 2**e
        else:
            top *= 1 + 2**e
    value, rem = divmod(top, bottom)
    assert rem == 0
    return value


def formula(n, primes, r):
    symbol = 1
    for e in divisors([p for p in primes if p != r]):
        h = gcd(n, e)
        if h == 1:
            symbol *= inverse_sign(n, r * e) * inverse_sign(n, e)
        else:
            symbol *= jacobi(r, repunit(h))
    return symbol


def main():
    first = 0
    for i in range(1, 129):
        for k in range(1, 129):
            if gcd(i, k) != 1:
                continue
            for h in [1, 3, 5, 7]:
                expected = inverse_sign(i, k) if h == 1 else 1
                assert jacobi(geometric(h, i), abs(geometric(h, k))) == expected
                first += 1
    print("Identity (2):", first)
    orders = mixed = tests = 0
    for d in range(5, 1001, 2):
        primes = factors(d)
        if 3 in primes or len(primes) != len(set(primes)):
            continue
        if any((q - 1) % r == 0 for q in primes for r in primes):
            continue
        orders += 1
        value = primitive_value(primes)
        for n in range(1, 2 * d, 2):
            if not n % d:
                continue
            r = max(q for q in primes if n % q)
            expected = jacobi(repunit(n), value)
            assert expected in (-1, 1)
            assert formula(n, primes, r) == expected
            mixed += int(gcd(n, d) > 1)
            tests += 1
    print("Orders, identity (3), shared-factor cases:", orders, tests, mixed)


if __name__ == "__main__":
    main()
