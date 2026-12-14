"""Replay the five-place scalar obstruction, not a residual counterexample.

Python 3.12.16 / python-flint 0.9.0 with FLINT 3.6.0. Uses the #908
two-contact checker for the four old shape types at a different exponent.
Run without Python -O, from this directory.
"""
from importlib.util import module_from_spec, spec_from_file_location
from math import isqrt
from pathlib import Path

from flint import nmod_poly as Poly

spec = spec_from_file_location("cycle", Path(__file__).with_name("yam-871-cycle257.py"))
cycle = module_from_spec(spec)
spec.loader.exec_module(cycle)
cycle.E = 6836944137150080082997
nmod = cycle.nmod
chi = cycle.chi


def fifth_place():
    p, z, m = 3583, 1988, 559667490
    b = m // p**2
    assert b == 43 and m // p == 156200
    assert pow(z, 9, p) == 1 and pow(z, 3, p) != 1 and nmod(9) == 0
    assert pow(p, 32, 257) == 1 and pow(p, 16, 257) == 256
    X = Poly([0, 1], p)
    H = Poly([0] + [b * pow(i, -1, p) for i in range(1, b + 1)], p)
    h, rem = divmod(H, X * (X - z))
    assert not rem and h(1) and h(z)
    # All other roots are noncontacts, including in nontrivial extensions.
    # The factorization is checked by product, and the periods by reduction;
    # no irreducibility assumption is needed for a period test.
    den, product, factor_norm = (X - 1) * (X - z), Poly([1], p), 1
    degrees = []
    for f, a in h.factor()[1]:
        assert a == 1 and f.leading_coefficient() == 1
        product *= f
        degrees.append(f.degree())
        period = p**f.degree() - 1
        if f.degree() == 1:
            assert pow(-int(f[0]), period, p) == 1
            tail = Poly([pow(-int(f[0]), nmod(period), p) - 1], p)
        else:
            assert X.pow_mod(period, f).is_one()
            tail = X.pow_mod(nmod(period), f) - 1
        assert tail.gcd(f).is_one()
        T = (tail * den.xgcd(f)[1]) % f
        assert (den * T - tail) % f == 0
        factor_norm = factor_norm * int(f.resultant(T)) % p
    assert product == h and sorted(degrees) == [1, 1, 1, 1, 1, 4, 13, 19]
    n = nmod(p * (p - 1))
    # Res(T, H_b)=(-1)^b b^(2-n) T(0) T(z) Res(h,T), deg T=n-2 odd.
    regular = (-1)**b * pow(b, 2 - n, p) * (-pow(z, -1, p))
    regular = regular * n * pow(z * (z - 1), -1, p) * factor_norm % p
    # Direct p^3 harmonic lift. Full blocks of length p^d(p-1)
    # in the d-digit inner sum vanish by geometric summation in z.
    w = pow(z, p**2, p**3)
    assert pow(w, p, p**3) == w and w % p == z
    A = 0
    for j in range(3):
        B = p**(3-j)
        length = (m // p**(2-j)) % (B * (p-1))
        # In the last row group the summands into blocks of length p.
        if j == 2:
            k, r = divmod(length, p)
            block = sum(pow(z, i, p) * pow(i, -1, p) for i in range(1, p))
            tail_sum = sum(pow(z, i, p) * pow(i, -1, p) for i in range(1, r + 1))
            y = pow(z, k, p)
            row = (y - 1) * pow(z - 1, -1, p) * block + y * tail_sum
        else:
            row = sum(pow(w, i, B) * pow(i, -1, B)
                      for i in range(1, length + 1) if i % p)
        A = (A + p**j * row) % p**3
    assert A == p**2 * 1699
    unit = regular * (A // p**2) % p
    assert (regular, unit, chi(unit, p)) == (2206, 176, 1)
    print("p 3583: unique order-9 contact, depth/unit (2, 1699), regular/full", regular, unit)
    return p**2


def main():
    cells = [
        (2, 109468015651671675592371, 2, 6),
        (3, 69066628139065655987266, 0, 1),
        (19, 25769746612962175989966, 3, 34742),
        (47, 19707672084246046111109, 0, 2),
        (1543, 10335437349770085691187, 1, 234196),
        (3583, 9271487900405609018028, 2, 559667490),
        (13879, 7955168258932807046576, 1, 196527),
        (23131, 7550799343855554893417, 1, 48005509),
    ]
    for p, k, t, m in cells:
        assert all(p % i for i in range(2, isqrt(p) + 1))
        cycle.check_window(p, k, t, m, m+1)
    assert all(257 % i for i in range(2, isqrt(257)+1))
    rows = [
        (19, 34742, (3, 9), (7, 17), ((3, 16), (1, 3), 12, 6)),
        (1543, 234196, (3, 771), (681, 728), ((1, 1400), (1, 1530), 690, 477)),
        (13879, 196527, (9, 2313), (871, 11949), ((1, 12747), (1, 4545), 10024, 387)),
        (23131, 48005509, (771, 2313), (9552, 22106),
         ((1, 6037), (1, 20970), 12595, 5805)),
    ]
    removed = {d: 1 for d in (3, 9, 771, 2313)}
    for row in rows:
        for d, part in cycle.verify_contacts(*row).items():
            removed[d] *= part
    q = 257
    H = [0] + [2520 // i for i in range(1, 10)]
    assert sum(H) % q == 190
    a = cycle.norm([1, 1, 1], H, q)
    b = cycle.norm([1, 0, 0, 1, 0, 0, 1], H, q)
    assert (a, b) == (148, 45)
    ratio = a**3 * pow(b, -1, q) % q
    assert ratio == 17 and ratio * pow(removed[3], -3, q) * removed[9] % q == 8
    removed[9] *= fifth_place()
    assert all(t % 8 == 5 and t % 3 == 1 for t in removed.values())
    assert removed[771] % q == removed[2313] % q == 1
    u, v = a * pow(removed[3], -1, q) % q, b * pow(removed[9], -1, q) % q
    assert (u, v) == (11, 46) == (pow(36, 2, q), pow(36, 6, q))
    assert u**3 % q == v
    print("scalar fit after removal: U/c^2, V/c^6 =", u, v)
    assert nmod(46) == 25
    seed = 3 * (1 + pow(2, nmod(46), 47)) % 47
    assert seed == 15 and pow(seed, 23, 47) == 46
    print("Band 2 at 47: seed 15 is a nonsquare; NOT residual")


if __name__ == "__main__":
    main()
