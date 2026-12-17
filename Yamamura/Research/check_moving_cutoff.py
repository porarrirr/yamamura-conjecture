"""A finite second-band cutoff and simultaneous signs. Requires only Python 3.12."""
from math import gcd, isqrt, lcm, prod


X = isqrt((8 << 3072) // 5) + 1
Y = 101 * X // 100
LIMIT = 50000
TESTS = (28560479, 28571087, 28574759, 28575167, 28589039, 28599239, 28603727, 28615967)


def check(ok, context):
    if not ok:
        raise ArithmeticError(context)


def is_prime(p):
    return p >= 2 and all(p % j for j in range(2, isqrt(p) + 1))


def active(p):
    """Some part of [X², Y²] intersects [2p^e,3p^e), for some e >= 1."""
    lo, hi = 0, 3073
    check(Y*Y < 2*p**hi, p)
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if 2*p**mid <= Y*Y:
            lo = mid
        else:
            hi = mid
    return lo > 0 and X*X < 3*p**lo


def character(p, m):
    return pow(3 * (1 + pow(2, m*m, p)), p//2, p)


def certify_prime(m, D, primes):
    # For each prime divisor of m, the order of 151 is divisible by D.
    check((m-1) % D == 0 and D*D > m and pow(151, m-1, m) == 1, "order")
    rest = D
    for q in primes:
        if rest % q:
            continue
        check(gcd(pow(151, (m-1)//q, m)-1, m) == 1, q)
        while rest % q == 0:
            rest //= q
    check(rest == 1, "partial factorization")


def main():
    check(3 << 3071 < X*X <= Y*Y < 7 << 3070, "third quarter")
    primes = [p for p in range(2, LIMIT+1) if is_prime(p)]
    small = [p for p in primes if p >= 5 and active(p)]
    D = lcm(2, *(p-1 for p in small))
    check(len(small) == 233 and D.bit_length() == 1311, "active primes")
    for p in TESTS:
        check(p % 408 == 71 and is_prime(p) and is_prime(p//2), p)
        check(2*p**124 <= X*X and Y*Y < 3*p**124, p)
        check(p//2 > LIMIT and pow(2, p//2, p) == 1, p)
    M = D * prod(p//2 for p in TESTS)
    check(M.bit_length() == 1501 and len(set(TESTS)) == 8, M)
    # Negative signs use m = 2 mod (p-1)/2, the other signs use 1.
    offsets = []
    for p in TESTS:
        v = p//2
        t = M//v
        offsets.append(t * pow(t, -1, v))
    extra = 50021
    check(is_prime(extra) and gcd(M, extra) == 1, extra)
    least = (Y-X+1)//M
    check(least == 764676184, least)
    for mask in range(256):
        x = 1 + sum(u for j, u in enumerate(offsets) if mask >> j & 1)
        m = X + (x-X) % M
        check((m-1) % D == 0 and gcd(m, M) == 1, mask)
        check((Y-m)//M + 1 >= least, mask)
        composite = m + M * ((-m * pow(M, -1, extra)) % extra)
        check(extra < composite <= Y and composite % extra == 0, mask)
        for j, p in enumerate(TESTS):
            bit = (mask >> j) & 1
            check(m % (p//2) == 1+bit, p)
            check(character(p, composite) == (p-1 if bit else 1), (p, mask))
        if mask == 255:
            prime = m + 30*M
            check(X <= prime <= Y, prime)
            certify_prime(prime, D, primes)
            check(all(character(p, prime) == 1 for p in small), "missed cutoff")
            check(all(character(p, prime) == p-1 for p in TESTS), "large signs")
            print("prime root", prime)
    print(f"active={len(small)} bits={D.bit_length()},{M.bit_length()} masks=256 min={least}")


if __name__ == "__main__":
    main()
