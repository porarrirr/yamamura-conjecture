"""Necessary size of the odd rational support in the upper layer.
Python 3.12.16, python-flint 0.9.0. No factorization of either layer.
"""
from itertools import islice
import sys
from flint import nmod_poly, fmpz


def characters(q):
    """A usable character requires both reversed resultants to be nonzero."""
    n = q*q
    for ell in range(3, 500, 2):
        if ell == q or not fmpz(ell).is_prime():
            continue
        b = n
        while b >= ell:
            b //= ell
        x = nmod_poly([0, 1], ell)
        h = nmod_poly([0]+[pow(i, -1, ell) for i in range(1, b+1)], ell)
        a = x.pow_mod(n, h)-1
        c = x.pow_mod(q, h)-1
        y = int(h.resultant(a))
        w = int(h.resultant(c))
        if not y or not w:
            continue
        # Division and multiplication have the same quadratic character.
        z = y*w*pow(int(h.leading_coefficient()), n-q-a.degree()+c.degree(), ell) % ell
        bits = [int(pow(i, (ell-1)//2, ell) != 1) for i in range(ell)]
        yield ell, bits[z], bits


def sieve(q):
    n = q*q
    M = 1 << (n.bit_length()-1)
    assert fmpz(q).is_prime() and q >= 7 and 6*M < 4*n < 7*M
    data = list(islice(characters(q), 34))
    target = sum(bit << i for i, (_, bit, _) in enumerate(data))
    if not target:
        return False
    T = (2*q-1)*(2*n-1)**2
    U = (T-1)//(4*n+1)
    small = {}
    passed = 0
    for b in range(2, (U-1)//(2*n)+1):
        z = 1+2*n*b
        if any(z % ell == 0 for ell, _, _ in data):
            continue
        passed += 1
        key = sum(bits[z % ell] << i for i, (ell, _, bits) in enumerate(data))
        if target == key:
            return False
        partner = small.get(key ^ target)
        if partner is not None and partner*z < T:
            return False
        if z*z < T:
            small.setdefault(key, z)
    print(q, "characters", len(data), "last", data[-1][0], "bits", target)
    print("T", T, "U", U, "max b", (U-1)//(2*n), "kept", passed, "keys", len(small))
    return True


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to check all assertions")
    if not sys.argv[1:]:
        assert sieve(1284263)
    for arg in sys.argv[1:]:
        print("certified" if sieve(int(arg)) else "inconclusive")
