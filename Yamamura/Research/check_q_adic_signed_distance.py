"""Independent exact arithmetic for the signed-distance note.

Python 3.12; SymPy for the lattice index and prime tests. The checker does
not need a factorization of either large conductor norm.
"""

from math import lcm, prod

from sympy import Matrix, isprime, primerange, primitive_root
from sympy.matrices.normalforms import hermite_normal_form


def reduce_phi(a, q):
    """Input is a cyclic vector of length q or q^2; retain a zero top block."""
    b = a[:]
    stride = len(b) // q
    for j in range(stride):
        c = b[j + (q - 1) * stride]
        for i in range(j, len(b), stride):
            b[i] -= c
    return b


def mul(a, b, q, modulus=0):
    n = len(a)
    assert n == len(b)
    c = [0] * n
    for i, u in enumerate(a):
        if u:
            for j, v in enumerate(b):
                c[(i + j) % n] += u * v
    c = reduce_phi(c, q)
    return [v % modulus for v in c] if modulus else c


def sigma(a, u, q):
    n = len(a)
    c = [0] * n
    for i, v in enumerate(a):
        c[i * u % n] += v
    return reduce_phi(c, q)


def weighted(q, size):
    n = q * q
    L = lcm(*range(1, n + 1))
    w = [L] + [0] * (size - 1)
    for j in range(1, n + 1):
        w[j % size] += L // j
    return reduce_phi(w, q)


def calc(q, exact=False):
    """Direct relative norm: multiply the q conjugates, not the expansion."""
    n, m = q * q, q**3
    L = lcm(*range(1, n + 1))
    c = L // n
    a = weighted(q, q)
    w = weighted(q, n)
    b = [1] + [0] * (n - 1)
    for j in range(q):
        b = mul(b, sigma(w, 1 + j*q, q), q, 0 if exact else m)
    assert not any(v for i, v in enumerate(b) if i % q)
    b = b[::q]
    h = reduce_phi([0] + [pow(j, -1, q) for j in range(1, q)], q)
    assert any(t % q for t in h)
    assert sum(i*v for i, v in enumerate(h)) % q == q - 1
    for u in range(1, q):
        assert all((v-u*t) % q == 0 for v, t in zip(sigma(h, u, q), h))
    assert [v*pow(c, -1, m) % m for v in a] == [1+n] + [0]*(q-1)
    predicted = [((i == 0) + n*t) % m for i, t in enumerate(h)]
    assert [v*pow(c, -q, m) % m for v in b] == predicted
    return a, b


def mult_matrix(a, q):
    return Matrix.hstack(*(Matrix(reduce_phi(a[-k:] + a[:-k], q)[:-1])
                           for k in range(q - 1)))


def den_norm(c, q):
    """D = den(c/conjugate(c)); compute gcd ideal as a sum of two lattices."""
    x, y = mult_matrix(c, q), mult_matrix(sigma(c, -1, q), q)
    g = abs(int(hermite_normal_form(x.row_join(y)).det()))
    norm = abs(int(y.det()))
    assert norm % g == 0
    return norm // g


def run(q):
    exact = q in (5, 7)
    a, b = calc(q, exact)
    if not exact:
        print(f"q={q}: direct mod q^3 norm and eigenvectors OK")
        return
    n = q * q
    M = prod(primerange(n//2 + 1, n))
    idx = []
    # q=5: Delta=(1-c); q=7: Delta=(1-c)(1-sigma_2).
    for t in range(1, q):
        c = mul(sigma(b, t, q), sigma(a, -1, q), q)
        if q == 7:
            c = mul(c, sigma(c, -2, q), q)
        d = den_norm(c, q)
        if t == 1:
            assert d * 2**(q-1) >= q**(2*q-1) * M**(q-1)
        else:
            assert d**3 * 2**(q-1) >= (q**3 * M)**(q-1)
        idx.append(d.bit_length())
    print(f"q={q}: all orientation denominator inequalities OK, bits={idx}")

    # Genuine lower-only support, not a counterexample to the conjecture.
    p = {5: 11, 7: 88725463}[q]
    assert isprime(p) and p % q == 1 and p % n != 1
    na = abs(int(mult_matrix(a, q).det()))
    nb = abs(int(mult_matrix(b, q).det()))
    assert na % p == 0 and na % (p*p) and nb % p
    z = pow(int(primitive_root(p)), (p-1)//q, p)
    roots = [pow(z, i, p) for i in range(1, q)]
    hits = [y for y in roots if sum(v*pow(y, j, p) for j, v in enumerate(a)) % p == 0]
    assert len(hits) == 1
    print(f"q={q}: lower-only p={p}, root={hits[0]}, depths (1,0)")


if __name__ == "__main__":
    for prime in (5, 7, 11, 13, 17, 19, 23, 29, 31):
        run(prime)
