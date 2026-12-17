"""Reproduce two finite controls for the small-prime and low-band obstruction."""
from math import lcm, prod

from sympy import ZZ, primerange
from sympy.polys.galoistools import gf_factor, gf_mul, gf_pow_mod


def leading(n, p):
    # Compute the largest p-power without floating point.
    a, b = 0, n.bit_length()
    while b-a > 1:
        i = (a+b)//2
        if p**i <= n:
            a = i
        else:
            b = i
    top = p**a
    assert top <= n < p*top
    return a, n//top


def coefficients(p, b):
    # Descending coefficients of H_b. The final zero is a simple root.
    return [pow(i, -1, p) for i in range(b, 0, -1)]+[0]


def build(n):
    small = large = 2
    active = {}
    for p in primerange(3, 601):
        e, b = leading(n, p)
        if p <= 37 or (p <= 73 and b <= 5):
            small = lcm(small, p, p-1)
            _, fs = gf_factor(coefficients(p, b), p, ZZ)
            assert sum((len(f)-1)*j for f, j in fs) == b
            for f, _ in fs:
                if f[-1]:
                    small = lcm(small, p**(len(f)-1)-1)
        elif b in (2, 3):
            large = lcm(large, p*p-1)
        else:
            continue
        active[p] = e, b
    return lcm(small, large), active, large


def certified_prime(floor, modulus):
    # Proth certificate. The 2-part is larger than sqrt(q).
    h = floor.bit_length()//2+3
    step = lcm(1 << h, modulus)
    for k in range(floor//step+1, floor//step+200000):
        q = k*step+1
        if any(q % p == 0 for p in SMALL):
            continue
        if pow(2, q-1, q) != 1:
            continue
        for base in SMALL:
            if (q-1) % base and pow(base, (q-1)//2, q) == q-1:
                assert (1 << (2*h)) > q and (q-1) % modulus == 0
                return q, h, k, base
    raise ValueError('no certificate found')


def run(bits, count):
    center = 319 << (count*bits-8)
    modulus, rows, joint = build(center**2)
    floors = [319 << (bits-8)] + [1 << bits]*(count-1)
    certificates = [certified_prime(t, modulus) for t in floors]
    primes = [q for q, _, _, _ in certificates]
    assert len(set(primes)) == count
    m = prod(primes)
    n = m*m
    assert n >> (n.bit_length()-3) == 6 and m >= center
    assert all(leading(n, p) == leading(center**2, p) for p in primerange(3, 601))
    divisors = [1]
    for q in primes:
        divisors = [d*s for d in divisors for s in (1, q, q*q)]
    tests = 0
    for p, (_, b) in rows.items():
        f = coefficients(p, b)
        # Check on the reduced algebra directly, without exponent reduction.
        _, fs = gf_factor(f, p, ZZ)
        radical = [1]
        for factor, _ in fs:
            radical = gf_mul(radical, factor, p, ZZ)
        # Check all nontrivial divisor lengths, including the full degree.
        for d in divisors[1:]:
            assert (d-1) % (p-1) == 0
            if sum(f) % p == 0:
                assert d % p == 1
            x = [1, 0] if b > 1 else []
            assert gf_pow_mod([1, 0], d, radical, p, ZZ) == x
            tests += 1
    # An unrestricted second-band test beyond the finite cutoff.
    for p in primerange(601, 100000):
        e, b = leading(n, p)
        if b == 2 and pow(3*(1+pow(2, n, p)), (p-1)//2, p) == p-1:
            print('larger detector (p, e):', p, e)
            break
    else:
        raise AssertionError('no larger detector')
    print('root factors, dyadic exponent, period bits, large-period bits:',
          count, n.bit_length()-1, modulus.bit_length(), joint.bit_length())
    print('rows, divisor checks, third-band primes beyond 73:',
          len(rows), tests, [p for p in rows if p > 73 and rows[p][1] == 3])
    print('certificate parameters (h, k, base):', [(h, k, a) for _, h, k, a in certificates])


SMALL = tuple(primerange(3, 500))
if __name__ == '__main__':
    run(960, 1)
    run(960, 2)
