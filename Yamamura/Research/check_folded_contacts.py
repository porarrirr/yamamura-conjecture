"""Finite tests of the split-place parity relation in folded-contacts.md."""
from math import isqrt
from sys import version

def prime(n):
    return n >= 2 and (n == 2 or (n % 2 and all(n % d for d in range(3, isqrt(n)+1, 2))))


def factors(n):
    for d in range(2, isqrt(n)+1):
        if n % d == 0:
            yield d
            while n % d == 0:
                n //= d
    if n > 1:
        yield n


def generator(q):
    divisors = list(factors(q-1))
    return next(g for g in range(2, q) if all(pow(g, (q-1)//r, q) != 1 for r in divisors))


def word(q, p, g):
    """Bits indexed by g^i modulo q up to inversion, packed least index first."""
    m = (q-1)//2
    assert (p-1) % (q*q) == 0
    for b in range(2, p):
        z = pow(b, (p-1)//q, p)
        if z != 1:
            break
    assert z != 1 and pow(z, q, p) == 1
    data = bytearray((m+7)//8)
    x = z
    for i in range(m):
        if pow(1+x, (p-1)//2, p) == p-1:
            data[i//8] |= 1 << (i % 8)
        x = pow(x, g, p)
    assert x*z % p == 1
    w = int.from_bytes(data, 'little')
    for r in factors(m):
        if r != 2:
            w ^= rotate(w, m//r, m)
    return w


def rotate(w, shift, m):
    return ((w << shift) & ((1 << m)-1)) | (w >> (m-shift))


def seed():
    # Independent replay of #743, including the actual constant one.
    from flint import nmod_poly
    q, p, r = 953, 9082091, 6048412
    n = q*q
    assert prime(p) and pow(r, n, p) == 1 and pow(r, q, p) != 1
    f = nmod_poly([1]+[pow(j, -1, p) for j in range(1, n+1)], p)
    assert f.gcd(f.derivative()) == nmod_poly([-r, 1], p)
    y = pow(r, p, p*p)
    v = 0
    for j in range(n, 0, -1):
        v = (v*y + pow(j, -1, p*p)) % (p*p)
    assert (v*y+1) % (p*p) == p*3292148


def companion_test(limit=100000):
    q, p0 = 953, 9082091
    m, g = (q-1)//2, generator(q)
    target = word(q, p0, g)
    assert target
    # A 64-bit projection suffices for rejection. A hit would need a full check.
    mask = (1 << 64)-1
    prefixes = set()
    count = 0
    for k in range(2, limit+1, 2):
        p = k*q*q+1
        if p == p0 or not prime(p):
            continue
        count += 1
        w = word(q, p, g)
        doubled = (w << m) | w
        prefixes.update((doubled >> i) & mask for i in range(m))
    t = target & mask
    assert t not in prefixes and all((t ^ x) not in prefixes for x in prefixes)
    print(q, g, limit, count, count*m, len(prefixes), target.bit_count(), hex(t))


def large_test():
    q = 1284263
    n = q*q
    m = (q-1)//2
    assert prime(q) and 6*(1 << 40) < 4*n < 7*(1 << 40)
    g = generator(q)
    weights = {}
    for k in range(2, 301, 2):
        p = k*n+1
        if prime(p):
            w = word(q, p, g)
            weights[k] = w.bit_count()
            assert w and all(rotate(w, m//r, m) != w for r in factors(m))
    print(q, g, weights)
    assert len(set(weights.values())) == len(weights) and len(weights) >= 2


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    print(version)
    seed()
    companion_test()
    large_test()
