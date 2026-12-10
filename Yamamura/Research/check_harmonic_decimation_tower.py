"""Exact cyclotomic 3-power norm replay by successive cubic relative norms."""
import argparse
from pathlib import Path
import subprocess
import tempfile

from flint import fmpz, fmpz_poly


def gmp_raw(path):
    data = memoryview(Path(path).read_bytes())
    pos = 0
    while pos < len(data):
        assert pos + 4 <= len(data), "missing GMP raw header"
        size = int.from_bytes(data[pos:pos + 4], "big", signed=True)
        pos += 4
        assert pos + abs(size) <= len(data), "truncated GMP raw integer"
        value = fmpz(int.from_bytes(data[pos:pos + abs(size)], "big"))
        yield -value if size < 0 else value
        pos += abs(size)


def canonical(a, modulus):
    # Reduce by Phi_d = 1 + Y^(d/3) + Y^(2*d/3).
    h = len(a)//3
    for i in range(h):
        c = a[i+2*h]
        a[i] -= c
        a[i+h] -= c
        a[i+2*h] = fmpz(0)
    if modulus is not None:
        a[:2*h] = [x % modulus if x.bit_length() >= modulus.bit_length() else x
                   for x in a[:2*h]]
    return a


def cyclic_mul(a, b, d, modulus):
    c = [fmpz(0) for _ in range(d)]
    for i, x in enumerate((fmpz_poly(a) * fmpz_poly(b)).coeffs()):
        c[i % d] += x
    return canonical(c, modulus)


def relative_cubic(a, modulus):
    """Norm under x^3=y using the identity A^3+yB^3+y^2C^3-3yABC."""
    d = len(a) // 3
    a, b, c = [canonical(a[i::3], modulus) for i in range(3)]
    def mul(u, v):
        return cyclic_mul(u, v, d, modulus)
    aa, bb, cc = [mul(mul(u, u), u) for u in (a, b, c)]
    abc = mul(mul(a, b), c)
    # y^d=1 suffices: working modulo it before specializing to primitive y.
    return canonical([aa[i] + bb[(i-1)%d] + cc[(i-2)%d] - 3*abc[(i-1)%d]
                      for i in range(d)], modulus)


def norm(a, modulus=None):
    while len(a) > 3:
        assert len(a) % 3 == 0
        a = relative_cubic(a, modulus)
    assert len(a) == 3
    A, B = a[0]-a[2], a[1]-a[2]
    u = A*A-A*B+B*B
    return u if modulus is None else u % modulus


def modular_catalog_check(a, r, n, constant):
    d = len(a)
    # Compare with an ordinary resultant at three controls. In the first
    # field also rebuild input coefficients from the original harmonic sum.
    from flint import nmod_poly
    for p in [2000107, 2000143, 2000269]:
        residues = [int(x % p) for x in a]
        if p == 2000107:
            sieve = bytearray(b"\x01") * (n + 1)
            D = 1
            for q in range(2, n + 1):
                if sieve[q]:
                    if q*q <= n:
                        count = (n-q*q)//q + 1
                        sieve[q*q:n+1:q] = bytes(count)
                    qa = q
                    while qa*q <= n:
                        qa *= q
                    D = D*qa % p
            from array import array
            inv = array("I", [0]) * (n + 1)
            inv[1] = 1
            coefficients = [constant] + [0] * (d - 1)
            for k in range(1, n + 1):
                if k > 1:
                    inv[k] = p - (p//k)*inv[p%k] % p
                coefficients[k % d] += inv[k]
            assert [D*v % p for v in coefficients] == residues
        col = nmod_poly(residues, p)
        x = nmod_poly([0, 1], p)
        expected = int(norm(list(map(fmpz,residues)), fmpz(p))) if r is None else int(r % p)
        assert (x**(2*d//3) + x**(d//3) + 1).resultant(col) == expected


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("cpp_replay", type=Path)
    p.add_argument("upper", type=Path, help="GMP raw output of the C++ replay")
    p.add_argument("a", type=int, choices=range(1, 7))
    p.add_argument("j", type=int, choices=range(1, 7))
    p.add_argument("--mod-only", action="store_true",
                   help="form the norm modulo the entire upper cofactor")
    args = p.parse_args()
    assert args.a <= args.j
    (upper,) = gmp_raw(args.upper)
    assert upper.bit_length() == 15_149_745 and upper % 7 in {3, 5, 6}
    t, d = 3 ** (args.j - args.a), 3 ** args.a
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "fold.raw"
        subprocess.run([str(args.cpp_replay.resolve()), "--fold", str(t),
                        str(d), str(path)], check=True)
        col = list(gmp_raw(path))
    assert len(col) == d
    mode = "exact norm residue" if args.mod_only else "exact norm"
    print(f"a={args.a} j={args.j} t={t}: computing {mode}", flush=True)
    r = norm(col, upper if args.mod_only else None)
    modular_catalog_check(col, None if args.mod_only else r, 1750329 // t, t)
    g = r.gcd(upper)
    print(f"a={args.a} j={args.j}: {mode} bits={r.bit_length()}, gcd bits={g.bit_length()}", flush=True)
    assert g == 1


if __name__ == "__main__":
    main()
