"""Integer certificate for §8 of research/strategies/local-coset-moment.md.

Run without -O.  Polynomials have ascending coefficients.  No third-party code.
"""
from math import gcd, isqrt, lcm

S, Q = 17, 1_253_377
MOD = Q**2
M = S * Q
N = M**2
COMMON = 565_561_318_417
ROOT = 79_956_655_808
ORD = 153
CONDUCTORS = (S, S*S, Q, S*Q, S*S*Q, MOD, S*MOD, N)
# p, primitive root, distinct prime divisors of p - 1, expected row
ROWS = (
    (151335226097779, 2, (2, 3, 673, 37477767731), 93),
    (151335226097791, 6, (2, 3, 5, 7, 191, 3773004889), 177),
    (151335226097821, 2, (2, 3, 5, 43, 19552354793), 194),
    (151335226097911, 6, (2, 3, 5, 19, 88500132221), 92),
    (151335226097959, 3, (2, 3, 7, 103, 2539, 13778147), 35),
    (151335226097963, 2, (2, 314261, 240779521), 97),
    (151335226097969, 3, (2, 11, 79, 3709, 2934563), 164),
    (151335226097977, 5, (2, 3, 29, 18797, 11567573), 111),
)


def prime(p):
    return p >= 2 and all(p % k for k in range(2, isqrt(p) + 1))


def certify(p, g, factors):
    """Order p-1 in the unit group forces p prime."""
    rem = p - 1
    assert pow(g, rem, p) == 1
    for v in factors:
        assert prime(v) and rem % v == 0 and pow(g, (p-1)//v, p) != 1
        while rem % v == 0:
            rem //= v
    assert rem == 1


def height(p):
    power = p
    while power * p <= N:
        power *= p
    return N // power


def remainder(a, b, p):
    a = a.copy()
    inv = pow(b[-1], -1, p)
    while len(a) >= len(b):
        k = len(a) - len(b)
        c = a.pop() * inv % p
        if c:
            for i in range(len(b) - 1):
                a[i+k] = (a[i+k] - b[i] * c) % p
    while a and not a[-1]:
        a.pop()
    return a


def power_x(d, h, p):
    """X^d mod a monic h. Fast reduction by reversed polynomial division."""
    size = len(h) - 1
    assert size > 0 and h[-1] == 1
    width = ((size + 1) * p**2).bit_length()
    width = (width + 7) // 8

    def pack(a):
        return int.from_bytes(b''.join(t.to_bytes(width, 'little') for t in a), 'little')

    def mul(a, b):
        # No carries between coefficient slots before reduction modulo p.
        if not a or not b:
            return []
        data = (pack(a) * pack(b)).to_bytes((len(a) + len(b) - 1) * width, 'little')
        return [int.from_bytes(data[i:i+width], 'little') % p
                for i in range(0, len(data), width)]

    inv = [1]
    for i in range(1, size):
        inv.append(-sum(h[-k-1] * inv[i-k] for k in range(1, i+1)) % p)

    a = [1] + [0] * (size-1)
    for bit in bin(d)[2:]:
        square = mul(a, a)
        top = square[size:][::-1]
        quot = mul(top, inv)[:len(top)][::-1]
        multiple = mul(quot, h)
        assert multiple[size:] == square[size:]
        a = [(x-y) % p for x, y in zip(square[:size], multiple or [0]*size)]
        if bit == '1':
            a = [(x-a[-1]*y) % p for x, y in zip([0] + a[:-1], h)]
    return a


def coprime(p, b, d):
    """Check gcd(H_b / X, X^d-1) = 1 over F_p."""
    assert 1 <= b < p
    if b == 1:
        return True
    h = [b * pow(i, -1, p) % p for i in range(1, b + 1)]
    a = power_x(d, h, p)
    a[0] = (a[0]-1) % p
    if d <= 500:
        assert remainder([p-1] + [0]*(d-1) + [1], h, p) == remainder(a, h, p)
    a = remainder(a, h, p)
    while a:
        h, a = a, remainder(h, a, p)
    return len(h) == 1


def check_support(z):
    d = MOD * z
    count = tested = high = 0
    common = False
    for idx in range(ORD):
        a = pow(ROOT, idx, MOD)
        g = ORD // gcd(idx, ORD)
        for i in range(max(1, z//S)):
            c = a if z == 1 else a + MOD * ((1 + S*i - a) * pow(MOD, -1, z) % z)
            f = lcm(g, S if i else 1)
            for p in range(c, N//(f+1) + 1, d):
                if p <= 2 or p % 2 == 0 or p in (S, Q):
                    continue
                count += 1
                # Negative filter only: a false positive would also face the gcd test.
                if any(pow(t, p-1, p) != 1 for t in (2, 3, 5) if t < p):
                    continue
                b = height(p)
                if b <= f:
                    continue
                assert pow(p, f, d) == 1 and coprime(p, b, d), (p, b, d)
                tested += 1
                high = max(high, b)
                if p == COMMON:
                    assert f == ORD and b == 802
                    common = True
    assert common
    print(f"z={z}: {count} odd candidates, {tested} gcd checks, max b={high}")
    return count, tested


def symbol(p, d):
    """Bit of the Legendre symbol of Phi_d(-2)."""
    rad = (S if d % S == 0 else 1) * (Q if d % Q == 0 else 1)
    k = d // rad
    value = pow(2, d, p) + 1
    if rad == S*Q:
        value *= (pow(2, k, p) + 1) * pow((pow(2, k*S, p)+1)*(pow(2, k*Q, p)+1), -1, p)
    else:
        value *= pow(pow(2, k, p) + 1, -1, p)
    t = pow(value, (p-1)//2, p)
    assert t in (1, p-1)
    return int(t == p-1)


def check_rank():
    basis = {}
    for p, root, factors, expected in ROWS:
        certify(p, root, factors)
        assert 2*p <= N < 3*p and N % p
        row = sum(symbol(p, d) << j for j, d in enumerate(CONDUCTORS))
        assert row == expected
        while row and row.bit_length() in basis:
            row ^= basis[row.bit_length()]
        assert row
        basis[row.bit_length()] = row
    assert len(basis) == 8
    print("rank of the eight conductor classes = 8")


def main():
    if not __debug__:
        raise SystemExit("Run without -O")
    assert prime(S) and prime(107)
    certify(Q, 5, (2, 3, 17))
    certify(COMMON, 5, (2, 3, 17, 53, 246739))
    assert Q-1 == ORD * 2**13 and ORD == 3**2 * S
    assert pow(ROOT, ORD, MOD) == 1
    assert all(pow(ROOT, ORD//t, Q) != 1 for t in (3, S))
    assert S*S <= isqrt(M) < Q and (Q-1)//2 > S
    assert bin(N).startswith('0b110') and height(107) == 2
    assert pow(3*(pow(2, N, 107)+1), 53, 107) == 106
    assert height(2) == 1 and all(pow(S, i, Q) != 1 for i in range(1, S))
    assert height(Q) == S*S and coprime(Q, S*S, S*S)
    counts = [check_support(z) for z in (1, S, S*S)]
    assert counts == [(541, 48), (38, 3), (27, 1)]
    check_rank()


if __name__ == "__main__":
    main()
