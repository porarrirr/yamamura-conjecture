"""Exact controls for ramified-odd-support.md. Python 3.12.16, python-flint 0.9.0."""

from math import gcd
from flint import fmpz, nmod_poly


def vpart(j, p):
    a = 0
    while j % p == 0:
        j //= p
        a += 1
    return a, j


def scaled(j, p, e, mod):
    a, t = vpart(j, p)
    return p**(e-a) * pow(t, -1, mod) % mod


def check_seed(p, u, k):
    """Use the whole nonidentity polynomial quotient, even at nonsplit roots."""
    N = u*u
    P = p**k
    n = N*P
    E = 0
    while p**(E+1) <= N:
        E += 1
    mod = p**(E+3)
    inv = pow(P, -1, N)
    # Index r records the class of the exponent mod p^k.
    # Each row is reduced mod Z^N-1. On the nonidentity quotient constant
    # coefficient arrays vanish, including for N=1.
    rows = [[0]*N for _ in range(P)]
    rows[0][0] = P*p**E
    for j in range(1, n+1):
        rows[j % P][inv*j % N] += scaled(j, p, k+E, mod)
    for row in rows[1:]:
        assert all((x-row[0]) % (mod//p) == 0 for x in row)
        assert sum(row) % (mod//p**2) == 0
    direct = [sum(col) % mod for col in zip(*rows)]
    seed = [0]*N
    for j in range(1, N+1):
        seed[j % N] += scaled(j, p, E, mod)
    assert (sum(direct)-sum(seed)) % (mod//p) == 0
    delta = [x-y for x, y in zip(direct, seed)]
    delta[0] -= P*p**E
    test = [delta[i]-delta[i-1] for i in range(N)]
    for s in range(1, p):
        test[(s*pow(p, -1, N)) % N] -= p**(E+2)*N*pow(s*s, -1, mod)
    assert all((x-test[0]) % mod == 0 for x in test)


def odd_factors(p, k):
    """Return every nonzero irreducible factor of odd root order."""
    x = nmod_poly([0, 1], p)
    H = nmod_poly([0] + [pow(i, -1, p) for i in range(1, k+1)], p)
    unit, fac = H.factor()
    remade = nmod_poly([int(unit)], p)
    odd = []
    for f, mult in fac:
        remade *= f**mult
        if f[0] and pow(x, vpart(p**f.degree()-1, 2)[1], f) == 1:
            odd.append(f)
    assert remade == H
    return odd


def digits(p, k):
    odd = odd_factors(p, k)
    if len(odd) != 1 or odd[0].degree() != 1:
        return None
    x = int(-odd[0][0]) % p
    if x == 1:
        return None
    d = next(i for i in range(1, p) if pow(x, i, p) == 1)
    assert d % 2 == 1
    z = pow(x, p, p*p)
    assert pow(z, d, p*p) == 1
    h = sum(pow(z, i, p*p)*pow(i, -1, p*p) for i in range(1, k+1)) % (p*p)
    assert h % p == 0
    # Generate all digits directly, including complete blocks.
    c = (h//p + sum(pow(x, j, p)*pow(j, -1, p)
                    for j in range(1, k*p) if j % p)) % p
    values = [c]
    for j in range(1, p):
        values.append((values[-1] + pow(x, k*p+j, p)*pow(j, -1, p)) % p)
    return d, x, c, [b for b, v in enumerate(values) if v == 0]


def sample_multiplicities():
    # Compare the predicted top-of-band contact with the actual whole gcd.
    for m, p, k, x in [(111, 37, 9, 26), (465, 31, 7, 7), (117, 3, 2, 1)]:
        n = m*m
        assert n*4//(1 << (n.bit_length()-1)) == 6
        t = 1
        while t*p <= n:
            t *= p
        assert n//t == k
        H = [0]*(n+1)
        for j in range(1, k+1):
            H[t*j] = pow(j, -1, p)
        g = nmod_poly([1]*n, p).gcd(nmod_poly(H, p))
        assert g == nmod_poly([-x, 1], p)**(p**vpart(n, p)[0] - (x == 1))
        print("gcd", m, p, g.degree())


if __name__ == "__main__":
    checked = 0
    for p in [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]:
        for u in range(1, 18, 2):
            for k in [2, 4]:
                if gcd(p, u) == 1 and p**k*u*u <= 250000:
                    check_seed(p, u, k)
                    checked += 1
    print("seed and row checks", checked)
    assert digits(31, 7) == (15, 7, 15, [])
    assert digits(31, 6) == (15, 14, 1, [])
    assert digits(37, 9) == (3, 26, 27, [10])
    sample_multiplicities()
    orders = {}
    for p in range(7, 1001, 2):
        if not fmpz(p).is_prime():
            continue
        result = digits(p, 6)
        if result:
            d, x, c, _ = result
            if c:
                orders.setdefault(d, (p, x, c))
    selected = [d for d in orders if fmpz(d).is_prime()]
    assert len(orders) == 29 and len(selected) == 17
    assert not set(selected).intersection(p for p, _, _ in orders.values())
    assert all(gcd(d, 115) == 1 for d in selected)
    assert orders[115][0] == 461
    print("p, D, x, first nonzero coefficient at second digit 0")
    for d, (p, x, c) in orders.items():
        print(p, d, x, c)
