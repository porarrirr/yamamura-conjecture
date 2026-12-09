import math
import sympy as sp

X = sp.symbols('X')


def v(q, a):
    assert a > 0
    k = 0
    while a % q == 0:
        a //= q
        k += 1
    return k


def bound(n, d, q):
    bmax = max((v(q, int(l)-1) for l in sp.factorint(d) if l != q), default=0)
    candidates = []
    for b in range(bmax + 1):
        u, x = 0, 1
        while x * (x+1) * q**b <= n:
            candidates.append(u+b)
            u, x = u+1, x*q
    return max(candidates)


def norm_residue(n, d, p, L):
    modulus = p*p
    a = [0]*d
    a[0] = L % modulus
    for j in range(1, n+1):
        a[j % d] = (a[j % d] + L//j) % modulus
    F = sp.Poly.from_list(a[::-1], X, domain=sp.ZZ)
    P = sp.Poly(sp.cyclotomic_poly(d, X), X, domain=sp.ZZ)
    return int(P.resultant(F.rem(P))) % modulus


def control(n, p, q, t, expected):
    assert sp.isprime(p) and p > n and math.isqrt(n)**2 == n
    h = (q-1) // (2**v(2, q-1))
    assert pow(p, h, q**t) != 1
    upper = [int(d) for d in sp.divisors(n) if d > 1 and v(q, int(d)) >= bound(n, int(d), q)+t]
    assert upper
    L = math.lcm(*range(1, n+1))
    odd = []
    for d in sp.divisors(n):
        if d == 1:
            continue
        f = int(sp.n_order(p, d))
        if f % 2 == 0:
            continue  # residue-degree norm valuation divisibility
        r = norm_residue(n, int(d), p, L)
        assert r != 0, (n, d, p, 'increase precision')
        if r % p == 0:
            odd.append((int(d), r//p))
    assert odd == expected
    assert len(odd) % 2 == 1 and not any(d in upper for d, _ in odd)
    print('actual control:', n, p, 'upper', upper, 'odd (d,residue/p)', odd)


control(81, 1039, 3, 2, [(3, 982)])
control(13689, 91099, 13, 1, [(9, 29093)])
# A genuine hard survivor beyond the current finite frontier: a constraint, not a witness.
s = 85293
n = s*s
k = n.bit_length()-1
assert 3*2**k <= 2*n < 7*2**(k-1)
assert sp.factorint(s) == {3:8, 13:1}
upper = [int(d) for d in sp.divisors(n) if d > 1 and v(3, int(d)) >= bound(n, int(d), 3)+6]
assert upper == [3**16, 13*3**16, 169*3**16]
assert bound(n, n, 3) == 10
assert bound(41553**2, 41553**2, 3) == 10  # bmax=2, budget improves h+bmax=11
print('residual cut:', s, n, k, upper, 'modulus', 3**6)
print('PASS')
