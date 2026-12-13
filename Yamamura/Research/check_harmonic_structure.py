"""Small exact checks for the weighted harmonic Hankel multiplicity."""
from math import comb
from sympy import Matrix, Poly, primitive_root, symbols

u = symbols("u")


def run(q, p, t):
    n = q*q
    assert (p-1) % n == 0
    root = pow(int(primitive_root(p)), (p-1)//n, p)
    ell = q-2*t+1

    def moment(r):
        return Poly(sum(pow(j, -1, p)*u**j for j in range(r, n+1, q))
                    + int(r == q), u, modulus=p)

    raw = {r: moment(r) for r in range(1, q+1)}

    def order(rows, a):
        def entry(i, j):
            return sum((-1)**k * comb(ell, k) * u**(ell-k)
                       * rows[1+i+j+k].as_expr() for k in range(ell+1))
        det = Poly(Matrix(t, t, entry).det(method="berkowitz"), u, modulus=p)
        assert not det.is_zero
        divisor = Poly(u-a, u, modulus=p)
        depth = 0
        while det.eval(a) == 0:
            det = det.exquo(divisor)
            depth += 1
        return depth

    actual = []
    artificial = []
    for b in range(q):
        a = pow(root, b, p)
        fibre = [pow(root, b+q*j, p) for j in range(q)]
        values = [(1+sum(pow(k, -1, p)*pow(y, k, p)
                         for k in range(1, n+1))) % p for y in fibre]
        h = sum(v != 0 for v, y in zip(values, fibre) if y != 1)
        d = max(0, t-h)
        depth = order(raw, a)
        assert depth >= d*(d+ell+int(b != 0))-int(b == 0 and d > 0)
        actual.append((h, depth))
        if b > 1:
            continue
        # Replace only integration constants. These are not actual F_n values.
        for h in range(t):
            for include_one in ([False, True] if b == 0 else [False]):
                support = [y for y in fibre if y != 1][:h]
                if include_one:
                    support.append(1)
                rows = {}
                for r, row in raw.items():
                    target = sum(pow(a*pow(y, -1, p), r, p) for y in support)
                    rows[r] = row + (target-int(row.eval(a))) % p
                d = t-h
                depth = order(rows, a)
                assert depth == d*(d+ell+int(b != 0))-int(include_one)
                artificial.append(depth)
    print(q, p, t, actual, artificial)


if __name__ == "__main__":
    run(5, 101, 2)
    run(7, 197, 3)
