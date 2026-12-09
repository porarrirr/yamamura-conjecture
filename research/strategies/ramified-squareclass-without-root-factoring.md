# Ramified squareclasses without factoring tame roots

Refs #1 (target, exploration), #56 (finite étale arithmetic),
#105/#110, #113/#116, #122 and #131. Primary role: mathematical
research. No target, graph or active route edits.

This independently audits #131, including the split finite-log-zero
case, and converts its per-root squareclass into an algorithm in a
single tame algebra. Neither factorization of the residue polynomial
nor evaluation in a chosen splitting field is needed. The algorithm
does not remove the requirement that the finite computation resolve
the tame valuations.

## Project out only the exceptional sector

For odd p, odd m>1 prime to p, h=floor(log_p m), a>=1, let
A=p^(h+a) F_(mp^a), R=(Z/p^M Z)[X]/G_m, and B its tame
coefficient vector in R. Permuting the roots by inverse Frobenius
is allowed, since it preserves the orbit data. Define over F_p
\[
 J=\gcd(\bar G_m,L_1), \qquad
 E=J/\gcd(J,X^p-X).
\]
Since G_m is squarefree, E is precisely the sector of NONSPLIT
finite-log-zero roots. This is the only sector where the wild
threshold correction in #131 is even: delta=2 there and delta=1
or 3 elsewhere. In particular a split finite-log zero must not
be removed by the projector.

Let D be the multiplicative order of p modulo m (all m-th roots
lie in F_(p^D)). Then e_0=1−E^(p^D−1) in R/p is the idempotent
for the E sector, including E=1. The iteration
e <- e²(3−2e) doubles the precision of each residue coordinate:
this polynomial has a double root at 0 and its difference from 1
has a double root at 1. In the unramified splitting ring, iterating
therefore makes e exactly 1 or 0 modulo p^M at the appropriate roots.
Use W=1+e(B−1). Its evaluations equal B on E, and 1 on the complement.

## Smith valuations encode root valuations

The lists of Smith valuations of multiplication by B and W in R
give the root valuations with multiplicities, truncated at M.
Indeed after faithfully flat unramified base change the evaluation
basis diagonalizes the tame algebra (pairwise distinct residues
give unit Vandermonde determinant). Smith invariants are preserved
by this base change, and are the sorted valuations of the diagonal
entries there. Equivalently use the dimensions of the successive
torsion quotients. The normalized determinant of B also recovers
the full tame norm's leading unit, if precision has resolved every
valuation.

At actual finite exponent a define
w(s)=min(a,max(0,floor((s−h−1)/2))). Let S_B and S_W be those lists;
let t=v(A(1)). Then #131's valuation of the resultant has parity
\[
 \sum_{s\in S_B}(s+w(s))-\sum_{s\in S_W}w(s)
 +\min(a,\max(0,\lfloor(t-h)/2\rfloor)).
\]
Its normalized unit is the normalized determinant of B; all wild
units and the omitted tame identity contribute no leading unit.
For the discriminant add a to valuation parity and multiply the
unit by (-1)^((n-1)/2)m. Synthetic deep values below exercise both
sides of the E projection; they are not claimed to occur for F_n.

## Finite stabilization certificate

Work with the tame approximants to the constants p^h K_t of #131.
For t!=1, retaining b=1 in the harmonic expansion gives the polynomial
p^(h+1) H_(mp)(X^(p^(-1))) modulo G_m, with tail valuation >=h+4.
Here the inverse exponent is taken modulo m. For t=1, retaining
b=2 gives p^(h+2) H_(mp²)(1), with tail >=h+4 because complete
p-blocks vanish modulo p. If all listed tame and identity valuations
are less than those tail bounds and resolved by the arithmetic
precision, the same lists and normalized determinant apply to the
constants. Use the formula above without the min(a,...) once
a exceeds every s−h and t−h. The strict inequality removes the
constant p^(h+a) in the actual A. If it fails this algorithm reports
unresolved and can try higher precision/longer harmonic truncations.
It does not equate a zero truncated digit with an identically zero
p-adic constant.

Example local witnesses for all even a>=2:
m=9,p=11 gives unit 2 at 11 with E of degree 2;
m=81,p=37 gives unit 8; m=121,p=29 gives unit 12. In all three
cases valuations are even and the indicated units are nonresidues.
They are explicit square-degree examples, not a claim that their
degree families were previously unknown. Conversely m=9,p=19
and m=121,p=31 have square local class by this calculation, showing
why stabilization at one chosen ramified prime does not settle the
full conjecture.

## Exact replay and audit

Replay: node Yamamura/Research/ramified_squareclass_without_root_factoring.js.
Hosted V8 exact BigInt: six actual finite-degree norm parity/leading
unit comparisons via direct multiplication in the full G_n quotient,
four synthetic checks with independent expected Smith data, and ten
finite seed pairs. Independently at p=59, m=29, tame residue 4
(split finite-log zero), the shifted-value cyclotomic norms have
valuations 119 at a=j=1 and 235 at a=2,j=1, normalized unit 1.
Earlier independent #100/#122 determinant controls reproduced
the distinct nonsplit finite-log-zero shift at p=11, m=3.

Standalone Node, Lean, cache, standard tests, verifier not run.
First formal task: tame evaluation as an unramified diagonalization
and the idempotent lift, then the Smith-to-parity formula.
Next: lake exe cache get; python3 -m unittest discover -s tests;
python3 scripts/verify.py. The uniform existence of a nonsquare
local class at some prime for each odd square degree remains open.
