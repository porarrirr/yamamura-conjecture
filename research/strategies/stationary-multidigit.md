# Stationary Taylor congruence beyond the second digit

Refs #1, #2, #11, #21, #30. Let p be an odd prime with p∤n,
q=p^e≤n<pq, A=q F_n over Z_p, and G=1+X+…+X^(n−1).
Write R=Res(G,A). Work in a common finite unramified splitting
extension and let alpha be a root of G. For any beta congruent to
alpha modulo p, the following bound holds:
`A(beta) = A(alpha) mod p^(e+2)`.

Indeed, write A(alpha+T)=Σ c_j T^j and differentiate as a polynomial
in T. Since A'=qG we have c_1=0 and j c_j=q [T^(j−1)]G(alpha+T).
The latter coefficient is integral. The j-th term for j≥2 has
valuation at least e+j−v_p(j)≥e+2. This proof does not divide in
the residue field. The abstract first-order nilpotent stationary congruence is kernel-checked in `Yamamura.Research.StationaryTaylorCongruence`; the higher-order Hasse coefficient bound is not. For p≥5 the bound is sharp for shifts of valuation
1: G'(alpha) is a unit by separability, so c_2=q G'(alpha)/2 has
valuation e, while j−v_p(j)≥3 for all j≥3. Thus a gain beyond this
precision needs informed lifting, not arbitrary lifts. (The lower
bound used here holds for p=3 too; the sharpness argument is not
asserted there.)

## Count the valuations with successive gcds

Start with D_1=gcd(G mod p,A mod p), so its roots correspond exactly
to the roots alpha where v_p(A(alpha))≥1. All residue roots of G
are simple since p∤n.

Inductively lift the coefficients of the monic D_j arbitrarily and
take B_j=A mod (lift D_j) modulo p^(j+1), for 1≤j≤e+1.
Each root of D_j lifts to a unique beta root of lift D_j in an
unramified extension. A(beta) and A(alpha) agree mod p^(j+1).
Every evaluation B_j(beta) is divisible by p^j; the Vandermonde
matrix on the beta is invertible over its ring of integers (the
residues are distinct), so every coefficient of B_j is divisible
by p^j. Then
`D_(j+1)=gcd(D_j, B_j/p^j mod p)`
has exactly the roots of valuation at least j+1. This argument also
shows independence from the chosen coefficient lifts. The contribution
known to v_p(R) is Σ deg D_j, over j=1,…,e+2; it is exact if the
last gcd is 1. Otherwise the sum is a lower bound, not a parity claim.
At odd n the scaling q^(n−1) is a square, and p∤n, so an odd exact
valuation certifies that the rational discriminant is not a square.

## Exact checks

`node Yamamura/Research/stationary_multidigit.js 1997`

The checker uses a Frobenius gcd prefilter from #2 and arithmetic
adapted from #11 (pinned `8da8668568cdc36d56990bc8101ac97f23faa30e`).
All integer operations in the configured ranges are exact. V8
matched 833 independent BigInt Bareiss determinant valuations
(for the full quotient using lcm(1,…,n), which differs by a p-unit).
One deliberately truncated comparison is (20,67), with actual
valuation 2, bound 2, and an unresolved residue factor. It is not
counted as an exact determination.

For n=5,9,…,1997, testing the 20 odd primes through 73 with p∤n, 17
pairs became exact beyond #11's mod-p² test. Four give new local
odd-valuation witnesses: (945,11), (1165,11), (1205,11), (1989,19);
all have valuation 3. The last three split it as 1+2 over two
different residue factors. This is not a coverage or minimality
claim. Standalone Node process, Lean 4.36 and repository harness
not run. The abstract stationary congruence is now formalized. The next formal obligations are the Hasse derivative
coefficient identity, the inequality j−v_p(j)≥2, and the unit
Vandermonde descent. The remaining mathematical gap is finding
a suitable degree-dependent prime on the hard degrees.
