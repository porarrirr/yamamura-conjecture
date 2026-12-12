# Quadratic reciprocity between actual critical values and their translates

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7641019750)), #689, #693, #695, #697, #701. Exploration. The example proving strict separation is expressly a constant shift, not a counterexample to Yamamura.

## Additional equations on the complete collision set

Let \(n=q^2\) for an odd prime \(q\) in strict Q3, \(A=L F_n\),
\(M\) the largest dyadic power below \(n\), and
\(W=\operatorname{Res}(S_n,A)\), \(S_n=(X^n-1)/(X-1)\).
The original discriminant has the squareclass of \(W\).
For \(d=q,q^2\), write \(K_d=\mathbb Q(\zeta_d)\) and
\(A_d=A(\zeta_d)\). Consider the two families of translates of
\(A_q,A_{q^2}\) in \(K_{q^2}\), or one family separately in its own
field. If \(W\) is square, every pair \((A_d^\sigma,A_e^\tau)\)
has product of quadratic Hilbert symbols **equal to \(+1\) over the
complete odd collision support**, in the indicated common field.
More generally, if all collision places are locally square and
one of these equations fails, there is an isolated prime of odd
valuation of \(W\). These are quadratic pairings of actual critical
values, rather than pairings of a critical value with a fixed
circular unit.

At a rational odd prime different from \(q\), write \(e_w\) for
the valuation parity at a place \(w\), \(u_w\) for the quadratic
character bit of the divided unit, and \(\delta\) for the common
character bit of \(-1\) in the residue field. For a single conductor
the translate-pair exponent at \(p\) is
\[
  b_p(j)=\sum_w\{\delta e_w e_{jw}+ e_w u_{jw}+u_w e_{jw}\}\pmod2.
\]
Changing the orientation \(j\) to \(j^{-1}\) gives the same sum.
This is the ordinary odd-residue Hilbert formula. Outside a collision,
there is at most one positive-depth place across both conductors,
and if one exists it has residue degree one (otherwise its corank
alone is at least two). A locally square \(W\) at such a prime
forces that depth even. Thus all pairings vanish there under the
square hypothesis, also after unramified extension to the common
conductor. Conversely a nonzero pairing outside the collision
set forces an odd rational valuation. At \(q\), \(A\) is a unit
on both fields (the unique term of maximal denominator depth
is \(X^{q^2}\)); pairing units in odd residue characteristic gives
\(+1\). Complex places contribute \(+1\).

## The dyadic cancellation and why it is global over a conductor

For an unramified extension of \(\mathbb Q_2\), the quadratic Hilbert
symbol of \(1+2u,1+2v\) is the sign of
\(\operatorname{Tr}_{k/\mathbb F_2}(\bar u\bar v)\). One elementary
norm proof: if \(u\) is a unit, \(\pi=\sqrt{1+2u}-1\) has Eisenstein
polynomial \(T^2+2T-2u\). A unit norm reducing to 1 comes from
\(x+y\pi\) with \(x\equiv1\bmod2\), and modulo 4 its divided digit
is \(-y-u y^2\). The image condition is the stated trace zero, by
substituting \(t=\bar u\bar y\) and using
\(\operatorname{im}(t\mapsto t+t^2)=\ker\operatorname{Tr}\).
Any such solution lifts with \(x=1\) by the derivative of
\(y+uy^2\). If \(\bar u=0\), the quadratic algebra is unramified
or split (replace the square root by \(1+2T\)); then all units are
norms and the same formula holds.

In the dyadic unit \(A(z)/z^M\) (the removed power is a square),
its divided principal digit is
\[
 \epsilon + z^{M/2}+z^{-M/2}\quad\text{in characteristic two},
 \qquad \epsilon=(L/M-1)/2\bmod2 .
\]
Only denominators \(M,M/2,3M/2\) can contribute mod 4 in Q3.
The digit is unchanged by \(z\mapsto z^{-1}\). This remains true
after automorphisms and after substituting \(z^q\) for the lower
conductor. Summing residue traces over dyadic primes is the same
as summing once over all geometric primitive roots. Their inverse
pairs are fixed-point-free and contribute twice the same product.
The total bit is therefore zero, even when an inverse pair lies
within a single Frobenius orbit. Local Hilbert reciprocity over
the number field now gives the claimed odd-place equations and
the isolated-prime alternative. The same proof works for
\(A+c\) with a rational integer \(c\equiv0\bmod4q\).

## Strict separation from the two previous Hasse signs

There are shifted inputs preserving **all** nonconstant harmonic
coefficients and the exact derivative for which the complete
collision support has locally square \(W\) and the Hasse pair
\((-1,+1)\), but the new equation fails.

Take \(n=25\), \(p=526651\), and prescribe
\(c\equiv-286798+2p\bmod p^2\).
The characteristic pencil \(D(T)=\operatorname{Res}(S_{25},A+T)\)
has nonzero discriminant \(\Delta\), divisible by \(p\), and
\(\gcd(D(0),D'(0))=31\). Prescribe \(c=0\) modulo the part of
\(|\Delta|\) prime to \(31p\), and modulo 8 and 5, and choose
\(c\bmod31\) to make the stationary gcd trivial (the replay finds
the least such residue). CRT gives an integer with all these
properties. At tame primes outside \(\Delta\) no shift can collide;
at its other prime divisors, the unshifted pencil or the specified
31 residue applies. The degree prime 5 remains a unit. Hence
the complete collision support is exactly \(\{p\}\).

At \(p\), the two depth-one contacts \(181713,159214\) both have
order 25. Their divided units are \(159929,351792\); the regular
resultant has unit 295241. Thus the normalized full unit is
429484, square, and the two previous Hasse signs are \((-1,+1)\).
The upper self-translate \(j=2\) gives bit 1, i.e. sign \(-1\).
This rejects the new collision-only equation and forces an isolated
odd-valuation prime outside \(p\), without naming that prime.
Unlike the #695 example, this controlled shift passes the old
conditions but is detected by the new reciprocity constraint.

## Actual constant-one anchor

At \(n=7307^2,\ p=102299\), independent local arithmetic checks
the two roots and depth-one units from #695 and the locally
square Hasse pair \((-1,+1)\). Both roots lie in the lower
conductor. Their self-translate at \(j=5515\) gives sign \(-1\).
The word is nonzero even after the product of commuting
differences along the subgroups of orders \(2,13,281\) in
\((\mathbb Z/7307\mathbb Z)^\times\): the replay gives the
eight signs at the identity and verifies their product is \(-1\).
At any nonsplit rational prime its word is invariant by its
nontrivial Frobenius subgroup, which contains one of those prime
order subgroups. The projected word there is zero.
Consequently reciprocity requires a second fully split rational
prime in the lower conductor with a nonzero projected pairing,
hence an odd ideal valuation. The independent complete lower
filter of [#701](https://github.com/porarrirr/yamamura-conjecture/pull/701)
places that companion above the degree. This does not prove the
companion is isolated, nor replace #701's separate rational
nonsquare proof at this anchor.

Verification: Python 3.12.16 / FLINT 0.9.0 / SymPy 1.14.0
replays the exact shift and anchor and 3,496 independent dyadic
Ramanujan evaluations including mixed pairs. Lean proves the
tame exponent algebra and commuting differences, not the
local-field or reciprocity link. Replay
\`python3 Yamamura/Research/check_collision_autocorrelation.py\`
and \`python3 scripts/verify.py\`.
First open goal: show that the actual collision words of any
prescribed strict-Q3 prime square cannot collectively satisfy
all the quadratic equations along with both older Hasse signs,
or use the projected mismatch to force an isolated contributor.
