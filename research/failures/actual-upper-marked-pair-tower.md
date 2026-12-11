# An actual marked order-q² pair need not be an angular witness

Refs #1, #663, #664 and
[actual upper pair towers](../strategies/actual-upper-pair-towers.md).

Rejected auxiliary inference on pure prime-power degrees:
for p≡1 mod q², a marked prime with precisely two
opposite imaginary-quadratic singular roots in the
order-q² conductor, both of depth one, forces a nonsquare
full angular unit at p.

Take n=79^1056, in strict Q3 with dyadic index 6656,
and p=37447. This is the **actual F_n with constant 1**.
The complete leading gcd on nonidentity torsion consists
of the two order-79² roots 32850 and 21813, of opposite
quadratic labels. Their actual divided digits are 7391
and 6937 and the regular resultant residue is 26415.
The full normalized angular unit is 17603=14255² mod p.
The real-quadratic mark (79/p)=−1 holds.

This is not a globally square discriminant: at p=31 the
actual full normalized word is the nonsquare 21. It is
also not an example at prime-square degree n=79²,
or at the highest conductor of the tower. The paired
factor is the fixed order-q² conductor. The same
configuration repeats at infinitely many actual strict-Q3
degrees, with the nonsquare witness at 31 preserved.

Replay: python3 Yamamura/Research/check_actual_upper_pair_towers.py
