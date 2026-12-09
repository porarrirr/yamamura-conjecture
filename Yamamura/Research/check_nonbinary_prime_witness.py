"""Exact actual-norm and above-prefix controls; no universal coverage claim."""
from math import gcd, isqrt, lcm, prod
import sympy as S

X = S.symbols('X')


def certify_prime(p):
    if p < 10000:
        assert p >= 2 and all(p % k for k in range(2, isqrt(p) + 1))
        return
    factors = {int(q): int(a) for q, a in S.factorint(p - 1).items()}
    assert prod(q**a for q, a in factors.items()) == p - 1
    for q in factors:
        certify_prime(q)
    # Full-factorization Lucas certificate; factorint is only a generator.
    for a in range(2, 1000):
        if pow(a, p-1, p) == 1 and all(gcd(pow(a, (p-1)//q, p)-1, p) == 1 for q in factors):
            return
    raise AssertionError('Lucas witness not found')


def norm(n, d):
    L = lcm(*range(1, n + 1))
    coeff = [0] * d
    coeff[0] = L
    for k in range(1, n + 1):
        coeff[k % d] += L // k
    A = S.Poly(sum(c * X**i for i, c in enumerate(coeff)), X, domain=S.ZZ)
    phi = S.Poly(S.cyclotomic_poly(d, X), X, domain=S.ZZ)
    v = int(phi.resultant(A))
    # Independent integer multiplication determinant in Z[X]/Phi_d.
    columns = []
    for j in range(phi.degree()):
        b = (A * S.Poly(X**j, X, domain=S.ZZ)) % phi
        columns.append([b.nth(i) for i in range(phi.degree())])
    assert int(S.Matrix(columns).det(method='bareiss')) == v
    return v


def strip(a, cutoff):
    for p in S.primerange(2, cutoff+1):
        while a % p == 0:
            a //= p
    return a


def strict_group_control():
    n = 25
    U, V = norm(n, 5), norm(n, 25)
    assert gcd(U, V) == 1
    big = 24050371891816688236678350611883781
    for p in (11, 31, 751, big, 97):
        certify_prime(p)
    assert U == 11 * 31**2 * 751 * big
    K = 751 * big
    assert K == 18061829290754332865745441309524719531
    assert U % 97 and V % 97
    assert K % 97 == 86 and pow(K, 48, 97) == 1
    assert pow(K, 3, 97) == 27  # nontrivial in the 32-primary quotient
    assert strip(V, n) % 97 == 53 and pow(53, 48, 97) == 1
    print('n=25: gcd=1, both binary signatures +1; lower 2-primary signature 27 mod 97')


def poly_pow(a, k, modulus):
    b = S.Poly(1, X, modulus=modulus.get_modulus())
    while k:
        if k & 1:
            b = (b * a) % modulus
        a = (a * a) % modulus
        k //= 2
    return b


def hard_control():
    s, p, q = 80265, 19, 5
    n, r = s*s, s*s//25
    k = n.bit_length() - 1
    assert 3 * 2**k <= 2*n and 4*n < 7 * 2**k
    assert s > 61304 and n % p and r % q
    certify_prime(p)
    pe, e = 1, 0
    while pe*p <= n:
        pe *= p
        e += 1
    m = n//pe
    assert (e, m) == (7, 7)
    H = S.Poly(sum(pow(j, -1, p)*X**(j-1) for j in range(1, m+1)), X, modulus=p)
    zpoly = S.Poly(X, X, modulus=p)
    expected = S.Poly(X+3, X, modulus=p)
    assert S.gcd(H, poly_pow(zpoly, r, H)-1) == expected
    # Independent full n-root gcd: no cancellation by any conductor.
    assert S.gcd(H, poly_pow(zpoly, n, H)-1) == expected
    # Split Teichmuller lift by independent enumeration modulo p^2.
    P = p*p
    lifts = [z for z in range(16, P, p) if pow(z, 9, P) == 1]
    assert lifts == [54] and pow(54, 3, P) != 1 and pow(54, n, P) == 1
    z = lifts[0]
    b = pe//p
    # First compute by denominator-valuation classes.
    c0 = sum(pow(j, -1, P)*pow(z, pe*j, P) for j in range(1, m+1)) % P
    c1 = p*sum(pow(j, -1, p)*pow(z, b*j, P) for j in range(1, n//b+1) if j%p) % P
    assert (c0, c1) == (342, 171)
    # Independent prefix coefficient evaluation; terms below e-1 vanish mod p^2.
    v = sum((pow(j//p, -1, P) if j%p == 0 else p*pow(j, -1, P))*pow(z, b*j, P)
            for j in range(1, n//b+1)) % P
    assert v == (c0+c1)%P == 152 and v%p == 0 and v != 0
    assert pow(p, 2, q) == 1 and p%q != 1 and pow(p, 2, q) == 1
    assert 5**14 <= n < 2*5**14  # local square at degree-prime probe 5
    print('s=80265: full gcd X+3, lift=54, p^e F_n(lift)=152 mod 361; v_19(P_n)=1')


if __name__ == '__main__':
    strict_group_control()
    hard_control()
