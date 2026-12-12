"""Exact scalar-character comparison at n = 25, using SymPy 1.14.0."""

from math import gcd, lcm

from sympy import Poly, cyclotomic_poly, jacobi_symbol, resultant, symbols


x, T = symbols("x T")
L = lcm(*range(1, 26))
A = Poly(L + sum((L // j) * x**j for j in range(1, 26)), x)
F = {d: Poly(cyclotomic_poly(d, x), x) for d in (5, 25)}


def pencil(d, direction):
    return Poly(resultant(F[d].as_expr(), A.as_expr() + T * direction, x), T)


R = {d: pencil(d, 1) for d in F}
W = R[5].eval(0) * R[25].eval(0)

# Two distinct common roots modulo 31. Both are in the lower conductor.
assert [r for r in range(1, 31) if pow(r, 25, 31) == 1 and A.eval(r) % 31 == 0] == [2, 4]
assert pow(2, 5, 31) == pow(4, 5, 31) == 1
assert gcd(W, (R[5] * R[25]).diff().eval(0)) == 31
assert W % 31**2 == 0 and W % 31**3 != 0
assert L // 25 % 5 == 1

# Direct check of every original upper probe via a common root modulo each p.
w = int(R[25].eval(0))
assert gcd(w, 31 * R[5].eval(0)) == 1
root = int(pencil(25, x).nth(1)) * pow(int(R[25].nth(1)), -1, w) % w
assert F[25].eval(root) % w == A.eval(root) % w == 0
old = [jacobi_symbol(1 - pow(root, a, w), w) for a in range(1, 25) if a % 5]
assert old == [1] * 20
assert jacobi_symbol(1 - 4 * pow(root, -1, w), w) == -1
assert F[25].eval(4) == 1100586419201 and A.eval(4) % F[25].eval(4) == 520636878942
assert jacobi_symbol(A.eval(4), F[25].eval(4)) == -1
print("Conductor 25: all 20 original signs +1, translated sign at 4 is -1")

for u, expected in [(1, (-1, 1)), (2, (1, -1)), (8, (-1, -1))]:
    t = 4 * 31 * u
    signs = tuple(jacobi_symbol(A.eval(t), F[d].eval(t)) for d in (5, 25))
    assert signs == expected
    assert jacobi_symbol(A.eval(t), F[5].eval(t) * F[25].eval(t)) == signs[0] * signs[1]
    print(t, signs, signs[0] * signs[1])
