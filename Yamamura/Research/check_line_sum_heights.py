"""Exact small checks of the table, Taylor and decomposition-group arguments."""
from itertools import combinations_with_replacement, product
from math import comb, gcd, prod

from sympy import Matrix, totient, primitive_root, n_order


def grid(sides):
    return list(product(*(range(s) for s in sides)))


def lattice(sides):
    """Rows are tensor products of e_i - e_last, indexed by the free corner."""
    cells = grid(sides)
    corner = grid([s - 1 for s in sides])
    basis = Matrix([[prod(int(a == b) - int(b == s - 1)
                          for a, b, s in zip(row, cell, sides))
                     for cell in cells] for row in corner])
    r = len(corner)
    assert (basis * basis.T).det() == prod(s ** (r // (s - 1)) for s in sides)
    for j in range(len(sides)):
        for cell in cells:
            if cell[j] == 0:
                columns = [idx for idx, other in enumerate(cells)
                           if other[:j] + other[j + 1:] == cell[:j] + cell[j + 1:]]
                assert all(sum(basis[i, u] for u in columns) == 0 for i in range(r))
    return basis


def tables(sides, C):
    B = lattice(sides)
    for x in product(range(-C, C + 1), repeat=B.rows):
        row = tuple(int(a) for a in Matrix([x]) * B)
        if all(abs(a) <= C for a in row):
            yield row


def jet_check():
    """Compare all Taylor rows with polynomial evaluation on the two free coordinates."""
    C = 3
    rows = list(tables((3,), C))
    assert len(rows) == 37
    beta = [tuple(C + x for x in a) + tuple(C - x for x in a) for a in rows]
    jets, moments = [], []
    for degree in range(5):
        for idx in combinations_with_replacement(range(6), degree):
            jets.append([prod(comb(b[i], idx.count(i)) for i in set(idx)) for b in beta])
        for j in range(degree + 1):
            moments.append([v[0] ** j * v[1] ** (degree - j) for v in rows])
        assert Matrix(moments + jets).rank() == Matrix(moments).rank() == comb(degree + 2, 2)
    print(f"Taylor rows: {len(jets)}, tables: {len(rows)}, rank: {len(moments)}")


def cyclic_check(d, orders, sides):
    """One row for each possible Frobenius, with unequal depths on its cosets."""
    cells = grid(sides)
    n = int(totient(d))
    gen = int(primitive_root(d))
    offsets = [sum(x * (n // ell) for x, ell in zip(v, orders)) % n for v in cells]
    assert all(n % ell == 0 and s <= ell for ell, s in zip(orders, sides))
    assert len(set(offsets + [(x + n // 2) % n for x in offsets])) == 2 * len(cells)
    A = list(tables(sides, 1))
    assert len(A) > 1
    for i in range(n):
        order = int(n_order(pow(gen, i, d), d))
        period = gcd(n, i)
        depth = [(j % period + 1) ** 2 for j in range(n)]
        assert all(depth[j] == depth[(j + i) % n] for j in range(n))
        diff = [depth[j] - depth[(j + n // 2) % n] for j in range(n)]
        gain = sum(max(sum(a * diff[(j + u) % n] for a, u in zip(row, offsets))
                       for row in A) for j in range(n))
        assert 0 <= gain <= 2 * len(cells) * sum(max(x, 0) for x in diff)
        if gcd(order, 2 * prod(orders)) > 1:
            assert gain == 0
    print(f"d={d}, sides={sides}, tables={len(A)}, Frobenius classes={n}")


if __name__ == "__main__":
    for shape in [(), (5,), (3, 7), (3, 5, 3)]:
        lattice(shape)
    jet_check()
    cyclic_check(9, (3,), (3,))
    cyclic_check(25, (5,), (5,))
    cyclic_check(49, (3, 7), (3, 3))
    cyclic_check(31, (3, 5), (2, 4))
    cyclic_check(31, (3,), (3,))
    cyclic_check(121, (5, 11), (3, 4))
