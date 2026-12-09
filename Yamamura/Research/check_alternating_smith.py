from itertools import combinations_with_replacement, product
from math import gcd, isqrt, lcm, prod

import sympy as S
from sympy.matrices.normalforms import smith_normal_form


def layers(ds):
    return [sum(v >= j for v in ds) for j in range(1, 4)]


def check_profiles():
    profiles = list(combinations_with_replacement(range(4), 3))
    count = 0
    for blocks in product(profiles, repeat=3):
        ds = sorted(v for block in blocks for v in block)
        b = [layers(block) for block in blocks]
        odd = sum(sum(row[j] for row in b) % 2 for j in range(3))
        alt = sum((-1)**i * v for i, v in enumerate(reversed(ds)))
        energy = min(sum(sum(s * row[j] for s, row in zip(signs, b))**2
                         for j in range(3))
                     for signs in product((-1, 1), repeat=3))
        separate = sum(sum(t % 2 for t in row) for row in b)
        assert alt == odd <= max(ds)
        assert energy >= odd and (energy - odd) % 4 == 0
        assert (sum(ds) - odd) % 2 == 0
        assert separate >= odd and (separate - odd) % 2 == 0
        count += 1
    print('profile controls:', count)


def check_full_actual():
    x = S.Symbol('x')
    for n in (9, 25):
        L = lcm(*range(1, n + 1))
        A = S.Poly(L + sum(L // j * x**j for j in range(1, n+1)), x)
        inv = []
        P = 1
        for d in S.divisors(n)[1:]:
            f = S.Poly(S.cyclotomic_poly(d, x), x)
            k = f.degree()
            a = A % f
            mat = S.Matrix(k, k, lambda i, j: ((a*S.Poly(x**j, x)) % f).nth(i))
            sn = smith_normal_form(mat, domain=S.ZZ)
            diag = [abs(int(sn[i, i])) for i in range(k)]
            R = int(S.resultant(f, A))
            assert prod(diag) == R > 0
            P *= R
            inv += diag
        # gcd/lcm sorting network, sorting every prime's valuations simultaneously.
        for i in range(len(inv)):
            for j in range(i+1, len(inv)):
                inv[i], inv[j] = gcd(inv[i], inv[j]), lcm(inv[i], inv[j])
        assert all(b % a == 0 for a, b in zip(inv, inv[1:]))
        E = prod(inv[-1::-2]) // prod(inv[-2::-2])
        assert P == E * prod(inv[-2::-2])**2 and inv[-1] % E == 0
        print('full actual Smith:', n, P.bit_length(), E.bit_length())


def check_strict_actual():
    x = S.Symbol('x')
    n, p, e = 115**2, 11, 3
    assert 3*2**12 <= n < 7*2**11 and n % p != 0
    m = n // p**e
    H = S.Poly(sum(pow(j,-1,p)*x**j for j in range(1,m+1)), x, modulus=p)
    r, b, k = S.Poly(1,x,modulus=p), S.Poly(x,x,modulus=p), n
    while k:
        if k & 1:
            r = (r*b) % H
        b = (b*b) % H
        k //= 2
    g = S.gcd(H, r-1).monic()
    assert g == S.Poly(x*x-x+5, x, modulus=p)
    mod = p**3
    values = []
    for z in (124, 735):
        assert pow(z,5,mod) == 1 and z % p != 1
        val, power = p**e % mod, 1
        for j in range(1,n+1):
            power = power*z % mod
            u, a = j, 0
            while u % p == 0:
                u //= p
                a += 1
            val = (val + p**(e-a)*pow(u,-1,mod)*power) % mod
        values.append(val)
    assert values == [1023, 242]
    assert values[0] % p == 0 and values[0] % p**2 != 0
    assert values[1] % p**2 == 0 and values[1] % p**3 != 0
    assert sum(b*b for b in (2,1)) == 5
    assert sum(b%2 for b in (2,1)) == 1
    print('strict actual:', n, p, g.as_expr(), values, 'energy 5 -> 1')


if __name__ == '__main__':
    check_profiles()
    check_full_actual()
    check_strict_actual()
