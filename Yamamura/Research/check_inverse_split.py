"""Exact controls for negative exponents and the constants of the sieve."""
from fractions import Fraction as F
from math import isqrt, log


def prime(p):
    return p > 1 and all(p % i for i in range(2, isqrt(p)+1))


def factors(n):
    """Map prime to maximal prime power dividing positive n."""
    result = {}
    q = 2
    while q*q <= n:
        while n % q == 0:
            result[q] = result.get(q, 1)*q
            n //= q
        q += 1
    if n > 1:
        result[n] = n
    return result


def integrals():
    # Teräväinen (6.1). Squared lower bound, then a rational upper sum.
    r, t, s = F('.49'), F('.41'), F('3.01')
    b = t*s-1
    assert b/t*(1-b/6)**2 > F('.72')**2
    h = F('.58')/32
    assert (31*h)**2 < 1-2/s < (32*h)**2
    upper = 0
    for i in range(32):
        u = 1-(i*h)**2
        y = s*u-1
        z = (y-1)/(y+1)
        assert 0 <= z < 1
        upper += h/r * 2*(z+z**3/(3*(1-z*z)))/u
    assert upper < F('.652')
    print('H(.49, .41, 3.01) gap > .068')


def negative(p, a):
    t = pow(-2, a*a, p)
    return pow(3*t*(t-1), p//2, p) == p-1


def q3(m):
    n = m*m
    return n >> (n.bit_length()-3) == 6


def check(m, p, e, a):
    n = m*m
    assert 2*p**e <= n < 3*p**e and m % 2
    assert (n+a*a) % ((p-1)//2) == 0
    assert pow(-2, n, p)*pow(-2, a*a, p) % p == 1
    assert pow(3*(1+pow(2, n, p)), p//2, p) == p-1


def examples():
    p = 3251
    assert prime(p) and factors(p-1) == {2: 2, 5: 125, 13: 13}
    m = 14947057
    assert prime(m) and q3(m)
    for k in range(8):
        check(m*p**k, p, 4+2*k, 1)
    m = 14947067
    n = m*m
    assert q3(m) and 2*p**4 <= n < 3*p**4
    assert (n+1) % 130 == 0 and (n+1) % 25 != 0
    value = 3*(1+pow(2, n, p)) % p
    assert value == 3024 == 905**2 % p and pow(value, p//2, p) == 1
    print('8 tower evaluations and one failed radical substitution')


def crt(x, modulus, t, q):
    return x + modulus*((t-x)*pow(modulus, -1, q) % q), modulus*q


def experiment():
    # One common interval. Every modular check below uses exact integers.
    X = 319 << 8192
    rows = []
    for p in range(11, 500000, 24):
        if not prime(p):
            continue
        fac = factors((p-1)//2)
        if any(q % 4 != 1 for q in fac):
            continue
        # The floating estimate only proposes e. Both endpoints are checked.
        e = int((2*log(X)-log(2))/log(p))
        if 2*p**e <= X*X and (101*X)**2 < 30000*p**e:
            rows.append((p, e, fac))
    total = kept = 0
    for a in range(1, 11):
        tests = [(p, e, fac) for p, e, fac in rows if negative(p, a)
                 and all(a % q for q in fac)]
        assert tests
        moduli = {}
        for p, _, fac in tests:
            assert a != 1 or p % 8 == 3
            for q, t in fac.items():
                moduli[q] = max(t, moduli.get(q, 1))
        # Supply all periods, then drop one shared factor.
        drop = max(moduli, key=lambda q: sum(q in f for _, _, f in tests))
        for missing in (None, drop):
            m, modulus = 3, 6
            for q, t in sorted(moduli.items()):
                root = next(u for u in range(2, q) if pow(u, (q-1)//2, q) == q-1)
                # Euler's criterion on a generator of the 2-part modulo q^j.
                i = pow(root, (t-t//q)//4, t)
                assert (i*i+1) % t == 0
                m, modulus = crt(m, modulus, 0 if q == missing else a*i, t)
            m = X + (m-X) % modulus
            assert 100*m <= 101*X and q3(m) and m % 3 == 0
            cost = {}
            weight = good = 0
            for p, e, fac in tests:
                w = 1+p % 7
                weight += w
                for t in fac.values():
                    cost[t] = cost.get(t, 0)+w
                total += 1
                if (m*m+a*a) % ((p-1)//2) == 0:
                    check(m, p, e, a)
                    good += w
                    kept += 1
            loss = sum(c for t, c in cost.items() if (m*m+a*a) % t)
            assert weight == good+loss and good > 0
    print('band rows, tests, retained, charged', len(rows), total, kept, total-kept)


if __name__ == '__main__':
    integrals()
    examples()
    experiment()
