# Reciprocal harmonic capacity counts distinct roots, not gcd multiplicities

Refs #1 and [the reciprocal-capacity proof](../strategies/q3-prime-square-orbit-capacity.md).

For H=sum(X^(j−1)/j,j=1..b), R=X^(b−1)H(1/X),
and W=X(H+R), the derivative identity W'=(b+1)R means that
the square of the *radical* of gcd(H,R) divides W/X if b<p−1.
It does not mean that gcd(H,R)^2 divides W/X in every band.

Exact counterexample over F_7 at b=4: gcd(H,R)=(X+1)^2,
while W=3X(X+1)^3. This is a counterexample to the polynomial
multiplicity inference, not an odd-torsion critical root or a
counterexample to Yamamura. For the actual primitive order-q²
roots in below-degree bands, H is simple there because
(XH)'=1+X+…+X^(b−1) never vanishes at these roots.

Reproduce with the reciprocal identity sweep in
Yamamura/Research/check_prime_square_top_below.py.
