"""Exact controls for the above-degree relative-degree and conductor cuts."""
from math import comb, factorial, prod
from resource import RUSAGE_SELF, getrusage
from time import monotonic

import sympy as sp

Y = sp.symbols("Y")


def q3(n):
    K = n.bit_length()-1
    return 6*2**K <= 4*n < 7*2**K


def ord_cert(p, d, f, prime_divisors):
    assert set(sp.factorint(f)) == set(prime_divisors)
    assert pow(p, f, d) == 1
    assert all(pow(p, f//ell, d) != 1 for ell in prime_divisors)


def fold(n, p, t, y):
    """F_n mod p (or p^2) in the quotient by X^t-y."""
    out = [0]*t
    out[0] = 1
    a = 1
    for i in range(1, n+1):
        k = i % t
        if not k:
            a = a*y % p
        out[k] = (out[k] + a*pow(i, -1, p)) % p
    return out


def poly(cs, p):
    return sp.Poly.from_list(list(reversed(cs)), Y, modulus=p)


def direct_gcd(n, p, d):
    P = sp.Poly(sp.cyclotomic_poly(d, Y), Y, modulus=p)
    return P.gcd(poly(fold(n, p, d, 1), p))


def witness_841():
    q, p, n = 29, 9281, 841
    assert sp.isprime(q) and sp.isprime(p) and q3(n) and q*q == n < p
    ord_cert(p, q, 1, ())
    ord_cert(p, n, q, (q,))
    # Independent resultant support: no primitive q^2 root. On q roots,
    # the sole nontrivial common zero equals 4267.
    assert direct_gcd(n, p, n).is_one
    assert direct_gcd(n, p, q) == sp.Poly(Y-4267, Y, modulus=p)
    # Independent complete enumeration of prime-conductor roots.
    g = sp.primitive_root(p)
    zs = [pow(int(g), (p-1)//q*j, p) for j in range(1, q)]
    f = poly(fold(n, p, q, 1), p)
    assert len(set(zs)) == q-1 and [z for z in zs if f.eval(z) == 0] == [4267]
    pp = p*p
    z = pow(4267, p, pp)
    assert z == 24209115 and pow(z, q, pp) == 1
    val = fold(n, pp, 1, z)[0]
    independent = (1+sum(pow(z, j, pp)*pow(j, -1, pp) for j in range(1, n+1))) % pp
    assert val == independent == 3061*p
    print("841: p=9281, entire discriminant valuation exactly 1")


def tower_controls():
    # h=4, e=1: all upper four conductors are eliminated by the new cut.
    p, n = 6577, 6561
    assert sp.isprime(p) and n == 3**8 < p and q3(n) and p%3 == 1 and p%9 != 1
    y = next(pow(a, (p-1)//3, p) for a in range(2,p) if pow(a, (p-1)//3,p) != 1)
    for j in range(1,9):
        t = 3**(j-1)
        ord_cert(p, 3**j, t, () if j==1 else (3,))
        # Both irreducible binomial blocks checked directly in their power bases.
        assert all(any(fold(n, p, t, z)) for z in (y, y*y%p))
    # Composite square root with maximal relative t=21 across both primes.
    s, p = 21, 463
    assert q3(s*s) and sp.isprime(p) and p>s*s
    ord_cert(p, s, 1, ())
    ord_cert(p, s*s, s, (3,7))
    assert direct_gcd(s*s, p, s*s).is_one
    print("6561 and 441: independent conductor-unit controls")


def joint_anchor():
    s, p, t, q, f = 20169, 407505019, 19683, 20667, 6806
    n = s*s
    assert sp.isprime(p) and q3(n) and p>n and n==t*q
    assert t*t<n and t*t+t*f>n
    ord_cert(p, q, f, (2, 41, 83))
    ord_cert(p, n, t*f, (2, 3, 41, 83))
    # This is an application of the joint bound, not a dense evaluation of F_n.
    print("20169^2: joint exclusion, t^2 alone would leave the orbit")


def interpolation_controls():
    # Finite differences of arbitrary sampled polynomials and exact residues.
    c = 0
    for q in range(3, 16):
        for t in range(2, q):
            m = q-t
            for p in (int(sp.nextprime(t*q)), int(sp.nextprime(2*t*q))):
                for a in range(t):
                    poly_coeff = [i*i+3*i-1 for i in range(m)]
                    def U(x):
                        return sum(u*pow(x, i, p) for i, u in enumerate(poly_coeff)) % p
                    assert sum((-1)**(m-j)*comb(m,j)*U(-t*(a+j)) for j in range(m+1)) % p == 0
                    # Recover the normalized positive coefficients by evaluating
                    # the pole numerator at the first m+1 distinct poles.
                    y = 2
                    left, right = 0, 0
                    for j in range(m+1):
                        i = a+j
                        A = prod(t*(k-i) for k in range(q) if k!=i) % p
                        B = prod(-t*i-k for k in range(1,t)) % p
                        left += (-1)**(m-j)*comb(m,j)*pow(y,i,p)*A*pow(B,-1,p)
                        C = factorial(i)*factorial(q-1-i)*pow(prod(t*i+k for k in range(1,t)), -1, p)
                        right += comb(m,j)*C*pow(y,j,p)
                    assert left % p == ((-1)**((m+a-t+1)%2)*pow(t,q-1,p)*pow(y,a,p)*right) % p
                    c += 1
    print(f"{c} independent finite-difference and pole-weight controls")


if __name__ == "__main__":
    start = monotonic()
    witness_841()
    tower_controls()
    joint_anchor()
    interpolation_controls()
    print(f"PASS: {monotonic()-start:.2f} s, {getrusage(RUSAGE_SELF).ru_maxrss} KiB peak RSS")
