from itertools import combinations
from math import gcd, isqrt, prod
from sympy import divisors, factorint, isprime, mobius, n_order, primerange


def phi2(d):
    assert d > 1 and d % 2
    num = den = 1
    for e in divisors(d):
        mu = int(mobius(d // e))
        if mu == 1:
            num *= (1 << e) + 1
        elif mu == -1:
            den *= (1 << e) + 1
    v, rem = divmod(num, den)
    assert not rem
    return v


def eligible(d):
    rad = prod(factorint(d))
    return d == rad or d >= rad * rad


def primitive_part(d, v):
    factors = factorint(d)
    q = max(factors)
    u = d // q ** factors[q]
    exceptional_prime = q if n_order(2, q) == 2 * u else 1
    assert gcd(v, d) == exceptional_prime
    if exceptional_prime != 1:
        assert v % (q * q) != 0
    return v // exceptional_prime, exceptional_prime


def square(x):
    return isqrt(x) ** 2 == x


def main():
    pieces = {}
    for d in range(3, 1002, 2):
        if not eligible(d):
            continue
        v = phi2(d)
        assert not square(v)
        r = prod(factorint(d))
        assert v % 8 == (3 if d == r else 1)
        primitive, q = primitive_part(d, v)
        if q == 1 or q % 8 != v % 8:
            assert not square(primitive)
            pieces[d] = primitive
    pairs = 0
    for s in range(3, 152, 2):
        selected = [d for d in divisors(s*s) if d in pieces]
        for a, b in combinations(selected, 2):
            assert gcd(pieces[a], pieces[b]) == 1
            pairs += 1
    exact = 0
    for s in (3, 5, 7, 9, 11):
        n = s*s
        u = ((1 << n) + 1) // 3
        f = factorint(u)
        assert all(isprime(p) for p in f)
        kernel = prod(p for p, e in f.items() if e % 2)
        ds = [d for d in divisors(n) if d in pieces]
        assert kernel >= prod(2*d+1 for d in ds)
        for d in ds:
            assert any(e % 2 and n_order(2, p) == 2*d for p, e in f.items())
        exact += 1
    shifts = 0
    for q in primerange(5, 84):
        if q % 12 != 11:
            continue
        for a in (2, 3):
            d = q**a
            v = phi2(d)
            assert v % 12 == 5 and gcd(v, d) == 1
            shifts += 1
    q, a, p, s, e = 47, 2, 618521, 687938095, 3
    d, n = q**a, s*s
    assert isprime(q) and isprime(p) and n_order(2, p) == 2*d
    assert pow(3, (p-1)//2, p) == p-1
    assert n % (2*d) == 3 and n % p != 0
    assert 2*p**e <= n < 3*p**e
    Q = 1 << (n.bit_length()-1)
    assert 6*Q <= 4*n < 7*Q
    assert pow(2, n, p) == 8
    assert pow(3*n*(pow(2,n,p)+1) % p, (p-1)//2, p) == p-1
    print(f'{len(pieces)} primitive-part checks, {pairs} coprimality pairs, {exact} fully factored square kernels, {shifts} prime-power shift checks; hard-quarter n={n}, p={p}, e={e}: PASS')


if __name__ == '__main__':
    main()
