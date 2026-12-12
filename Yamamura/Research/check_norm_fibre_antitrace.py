"""Exact local replay for n=165²; requires python-flint and SymPy."""
from itertools import product
from math import prod

from flint import nmod_poly
from sympy import isprime


DELTAS = (-3, 5, -11)
N = 165**2
P0 = 181


def multiply(v, w):
    out = [0]*8
    for i, a in enumerate(v):
        for j, b in enumerate(w):
            out[i^j] += a*b*prod(d for k, d in enumerate(DELTAS)
                                if (i&j)>>k&1)
    return out


def conj(v, k):
    return [(-1)**((i&k).bit_count()) * a for i, a in enumerate(v)]


def norm(v):
    a = [1]+[0]*7
    for i in range(8):
        a = multiply(a, conj(v, i))
    assert a[1:] == [0]*7
    return a[0]


def leg(a, p):
    b = pow(int(a)%p, (p-1)//2, p)
    assert b in (1, p-1)
    return -1 if b == p-1 else 1


def unit_mod_p(n, p):
    e = 1
    while e*p <= n:
        e *= p
    x = nmod_poly([0,1], p)
    W = nmod_poly([1]*n, p)
    H = nmod_poly([0]+[pow(j,-1,p) for j in range(1,n//e+1)], p)
    # F_n scaled by e agrees with H(X)^e modulo p.  The extra
    # L/e factor in the full critical resultant has even exponent n-1.
    return pow(int(W.resultant(H)), e, p)


def witness_181():
    n, p, r = N, P0, 132
    M = 1<<(n.bit_length()-1)
    assert 6*M <= 4*n < 7*M and isprime(p)
    assert 1 < r < p and pow(r,3,p) == 1
    assert all(leg(d,p) == 1 for d in DELTAS)
    X = nmod_poly([0,1],p)
    H = nmod_poly([0]+[pow(j,-1,p) for j in range(1,n//p+1)],p)
    assert H.gcd(X.pow_mod(n,H)-1) == X-r
    x = pow(r,p,p*p)
    assert pow(x,n,p*p) == 1
    # pF_n at the unique stationary critical root; p²>n.
    u = p
    xj = 1
    for j in range(1,n+1):
        xj = xj*x % (p*p)
        u = (u + (p if j%p else 1)*pow(j if j%p else j//p,-1,p*p)*xj)%(p*p)
    assert u == 73*p
    return u//p


def replay_twist():
    V = [1,1,1,0,1,0,0,0]
    A = norm(V)
    assert A == 2**8*199 and isprime(199)
    assert V[0]*V[3] != V[1]*V[2]  # Not a product of three separate factors.
    p = P0
    r,s,t = [next(i for i in range(1,p) if i*i%p==d%p) for d in DELTAS]
    numerator = denominator = 1
    for j,k in product((1,-1),repeat=2):
        numerator = numerator*(1+r+j*s+k*t)%p
        denominator = denominator*(1-r-j*s-k*t)%p
    assert numerator*denominator%p == A%p
    local_ratio = numerator*pow(denominator,-1,p)%p
    assert leg(local_ratio,p) == leg(A,p) == -1
    q = 199
    assert N%q and A%(q*q)
    h = unit_mod_p(N,q)
    assert h == 134 and leg(h,q) == -1
    return A,local_ratio,q,h


if __name__ == "__main__":
    print("actual singleton", N, P0, witness_181(),flush=True)
    print("twist norm, split ratio, contact-free prime, resultant unit", replay_twist())
