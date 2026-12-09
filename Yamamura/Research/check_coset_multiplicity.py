"""Exact finite controls of the coset compression theorem (Python 3 + SymPy)."""
from math import comb, gcd, factorial, prod, isqrt
from sympy import Poly, Symbol, divisors, isprime, n_order, primerange, factorint
import sys
import sympy

Y = Symbol('Y')


def poly(cs, p):
    return Poly.from_list(list(reversed(cs)), Y, modulus=p)


def check(n, J, p):
    assert p > n and isprime(p) and n % J == 0
    M = n // J
    # Y B_r; the last row is B_0 from the residue decomposition.
    rows = [poly([int(r == J)] + [pow(J*h+r, -1, p) for h in range(M)], p)
            for r in range(1, J+1)]
    weights = [(-1)**(r-1)*comb(J-1, r-1) for r in range(1, J+1)]
    T = poly([(-1)**(J-1)] + [factorial(J-1)*pow(prod(range(J*h+1,J*h+J+1)), -1, p) % p for h in range(M)], p)
    assert T == sum((w*f for w,f in zip(weights, rows)), poly([0], p))
    S = poly([1]*M, p)
    y = poly([0, 1], p)
    for r, f in enumerate(rows, 1):
        assert J*y*f.diff()+(r-J)*f == y*S
    common = S
    for f in rows:
        common = common.gcd(f)
    compressed = S
    derivative = T
    for _ in range(J+1):
        compressed = compressed.gcd(derivative)
        derivative = derivative.diff()
    assert common == compressed
    assert (J+1)*common.degree() <= M
    assert common.gcd(derivative).degree() == 0
    return common.degree()


def parameters(d, p):
    B = int(n_order(p, prod(factorint(d))))
    return d//gcd(d, pow(p,B,d)-1), B


def support_example():
    n, p, J, B = 3249, 5419, 19, 9
    assert isprime(p) and p > n and isqrt(n)**2 == n
    k = n.bit_length()-1
    assert 3*2**k <= 2*n and 4*n < 7*2**k
    for d in (361, 1083, 3249):
        assert parameters(d,p) == (J,B) and int(n_order(p,d)) == J*B
        assert J*J<n and J*(J+1)*B>n
    assert check(n,J,p) == 0
    return n,p,J,B


def shared_budget():
    n,p,J=441,457,7
    assert isprime(p) and p>n
    ds=(49,147,441)
    assert all(parameters(d,p)==(J,3) for d in ds)
    assert 3<=n//(J*(J+1))<9
    return n,p,ds


if __name__ == '__main__':
    count = nonempty = 0
    for n in range(3, 66, 2):
        for J in divisors(n):
            for p in list(primerange(n+1,n+70))[:3]:
                nonempty += check(n,J,p)>0
                count+=1
    assert check(25,1,751)>0
    print('Python', sys.version.split()[0], 'SymPy', sympy.__version__)
    print('small exact controls', count, 'nonempty', nonempty, '; positive n=25,p=751')
    print('hard-quarter support example (n,p,J,B):', support_example())
    print('shared budget example:', shared_budget())
