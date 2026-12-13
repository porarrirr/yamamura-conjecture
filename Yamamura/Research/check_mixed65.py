"""Finite residue checks and actual 325² order-65 projection. Python 3.12 + python-flint 0.9.0."""
import argparse
from math import gcd, isqrt
from flint import fmpz, fmpz_poly, nmod_poly


def primes(bound):
    flags = bytearray([1]) * (bound + 1)
    for p in range(2, isqrt(bound) + 1):
        if flags[p]:
            flags[p*p::p] = bytes(1 + (bound - p*p) // p)
    return (p for p in range(2, bound + 1) if flags[p])


def row(b, p):
    return nmod_poly([pow(i, -1, p) for i in range(1, b + 1)], p)


def check_bands():
    assert all(pow(5, k, 13) != 1 and pow(13, k, 5) != 1 for k in range(1, 4))
    assert pow(5, 4, 13) == pow(13, 4, 5) == 1
    v = 13**8 - 1
    v //= v & -v
    assert v == 25491585 and v % 5 == 0 and v % 25
    x = nmod_poly([0, 1], 13)
    for b in range(1, 13):
        h = row(b, 13)
        if h.degree() == 0:
            continue
        z = x.pow_mod(v // 5, h)
        q = sum(z**k for k in range(5)) % h
        assert h.gcd(q).degree() == 0
    print("All 12 bands pass at 13.")


def plus(i):
    return gcd(i, 65) == 1 and (pow(i, 2, 5) == 1) == (pow(i, 6, 13) == 1)


def actual_65(n):
    # Use the same primitive 65th root throughout. Plus period is (1+sqrt(65))/2.
    m = 1 << (n.bit_length() - 1)
    assert 6*m < 4*n < 7*m and n % 65 == 0
    L = fmpz(1)
    for p in primes(n):
        e = p
        while e * p <= n:
            e *= p
        L *= e
    coeffs = [fmpz(0) for _ in range(65)]
    coeffs[-m % 65] = L
    for j in range(1, n + 1):
        coeffs[(j - m) % 65] += L // j
    phi = fmpz_poly.cyclotomic(65)
    half = [i for i in range(65) if plus(i)]
    t = (fmpz_poly([int(plus(i)) for i in range(65)]) % phi) + 2
    assert (t*t - 5*t - 10) % phi == 0
    factors = []
    for i in half:
        inv = pow(i, -1, 65)
        factors.append(fmpz_poly([coeffs[k*inv % 65] for k in range(65)]) % phi)
    while len(factors) > 1:
        factors = [(factors[i]*factors[i+1]) % phi if i+1 < len(factors)
                   else factors[i] for i in range(0, len(factors), 2)]
    B = factors[0]
    i = next(i for i in range(1, 48) if t[i] != 0)
    b = B[i] // t[i]
    a = B[0] - b*t[0]
    assert a + b*t == B and a % 8 == 5 and b % 8 == 0
    g = a.gcd(b)
    a //= g
    b //= g
    R = a*a + 5*a*b - 10*b*b
    assert a > 0 and R > 0 and R % 8 == 1 and (R*g).gcd(65) == 1
    assert pow(int((a*g) % 5), 2, 5) == 1 and pow(int(((a-4*b)*g) % 13), 6, 13) == 1
    assert (-a*b).jacobi(R) == -fmpz(-10).jacobi(g)
    assert (-(a-4*b)*b).jacobi(R) == -fmpz(26).jacobi(g)
    assert g == 1 and R.bit_length() == 7316777
    assert R % 33931 == 0 and R % (33931**2) != 0
    assert (-a * pow(int(b % 33931), -1, 33931)) % 33931 == 17464
    upper_sieve(n, R)
    print("325²: order-65 content", g, "norm bits", R.bit_length(), "two signs -1,-1")


def contact_check(n):
    # For every possible odd valuation prime ≤ n, check exact order-65 contact.
    phi = list(map(int, fmpz_poly.cyclotomic(65)))
    count = 0
    found = []
    for p in primes(n):
        if p % 5 != 1 or p % 13 not in (1, 3, 9):
            continue
        P = p
        while P*p <= n:
            P *= p
        b = n // P
        if b == 1:
            continue
        count += 1
        h = row(b, p)
        if h.gcd(nmod_poly(phi, p)).degree() > 0:
            found.append((p, b))
    assert count == 331 and found == [(33931, 3)]
    p = 33931
    h = row(3, p)
    x = nmod_poly([0, 1], p)
    # Full nonidentity stationary gcd at this prime, since h(1) != 0.
    assert h(1) != 0 and h.gcd(x.pow_mod(n, h) - 1) == x + 1596
    z = p - 1596
    assert pow(z, 65, p) == 1 and pow(z, 5, p) != 1 and pow(z, 13, p) != 1
    lift = pow(z, p, p*p)
    assert lift == 474625232 and pow(lift, n, p*p) == 1
    v = p
    power = 1
    for j in range(1, n + 1):
        power = power * lift % (p*p)
        g = gcd(j, p)
        v += (p//g) * pow(j//g, -1, p*p) * power
    assert v % (p*p) == 31801 * p
    t = (2 + sum(pow(z, i, p) for i in range(65) if plus(i))) % p
    assert t == 17464 and pow(t, (p-1)//2, p) == 1 and pow(t+4, (p-1)//2, p) == p-1
    print("325²: 331 bands; only p=33931, singleton order 65, depth 1, signs +1,-1")



def second_contact(n):
    p = 1886821
    assert fmpz(p).is_prime() and p > n
    f = nmod_poly([1] + [pow(j, -1, p) for j in range(1, n+1)], p)
    stationary = nmod_poly([1] * n, p)
    assert f.gcd(stationary) == nmod_poly([1427098, 1], p)
    z = p - 1427098
    assert pow(z, 65, p) == 1 and pow(z, 5, p) != 1 and pow(z, 13, p) != 1
    lift = pow(z, p, p*p)
    assert lift == 2600703958715 and pow(lift, n, p*p) == 1
    v = 1
    power = 1
    for j in range(1, n+1):
        power = power * lift % (p*p)
        v += power * pow(j, -1, p*p)
    assert v % (p*p) == 1612839 * p
    t = (2 + sum(pow(z, i, p) for i in range(65) if plus(i))) % p
    assert t == 27268 and pow(t, (p-1)//2, p) == 1 and pow(t+4, (p-1)//2, p) == p-1
    print("325²: p=1886821, singleton order 65, depth 1, signs +1,-1")


def upper_sieve(n, R):
    bound, step = 10**9, 10**8
    assert isqrt(bound) < n
    sieve = [p for p in primes(isqrt(bound)) if 130 % p != 0]
    classes = [x for x in range(65) if x % 5 == 1 and x % 13 in (1, 3, 9)]
    assert classes == [1, 16, 61]
    count = 0
    for start in range(0, bound, step):
        values = []
        for a in classes:
            # Integers a+65j in (max(start,n), start+step], restricted to odd parity.
            low = (max(start, n) - a) // 65 + 1
            end = (start + step - a) // 65 + 1
            if (a + 65*low) % 2 == 0:
                low += 1
            x = a + 65*low
            size = (end-low+1)//2
            flags = bytearray([1])*size
            for p in sieve:
                k = (-x*pow(130, -1, p)) % p
                if k < size:
                    flags[k::p] = bytes(1+(size-1-k)//p)
            values.extend(fmpz(x+130*i) for i, keep in enumerate(flags) if keep)
        count += len(values)
        while len(values) > 1:
            values = [values[i]*values[i+1] for i in range(0, len(values)-1, 2)] + (
                [values[-1]] if len(values) % 2 else [])
        assert values[0].gcd(R) == (1886821 if start == 0 else 1)
    assert R % (1886821**2) != 0
    print("Eligible primes above n through 10^9:", count, "only contact: 1886821")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--full", action="store_true", help="also compute exact order-65 norm and sieve to 10^9")
    args = parser.parse_args()
    check_bands()
    contact_check(325**2)
    second_contact(325**2)
    if args.full:
        actual_65(325**2)
