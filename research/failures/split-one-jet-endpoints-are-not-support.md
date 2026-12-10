# A single geometric cofactor jet can pass both endpoints without support

Refs #1 and [the companion cut](../strategies/split-geometric-cofactor-and-small-complements.md).

False assertion: if the first forced cofactor remainder from the leading
harmonic derivative has the exact degree, leading coefficient and constant
coefficient required of the complementary polynomial, the proposed root
package must divide the leading harmonic polynomial.

Over the field with 11 elements, take leading digit 8 and the proposed roots
2, 5, 6, 7. Their polynomial is
G = X^4 + 2X^3 + 5X + 2. The first forced remainder is
V = 7X^3 + 9X^2 + 7X + 6. Its degree is exactly 3, its leading coefficient
is 1/8, and G(0)V(0) = 1. Nevertheless the remainder of K_8 modulo G is
6X^3 + X^2 + 6X + 10, nonzero. The second forced remainder has degree 7
and rejects this support candidate.

This is an auxiliary finite-field counterexample, not a discriminant
counterexample and not an actual prime-square collision. With sufficiently
many jets that the derivative congruence overshoots its full degree,
the degree cutoff is exact; the failure only concerns premature acceptance.
Replay: `python3 Yamamura/Research/check_split_geometric_cofactor.py`.
