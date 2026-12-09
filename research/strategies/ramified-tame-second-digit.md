# The first fractional correction above a tame critical root

Refs #1 (target, exploration), #40/#45 (ramified transfer), #80
(exact-order layer transfer), #90/#95 (fixed-multiplier families).
Primary role: mathematical research; characteristic-p Frobenius multiplicity algebra is Lean verified, while the Taylor coefficient is not. No target, graph or route changes.

## Claim and application

Let p be an odd prime, m be prime to p, N=mp, h=floor(log_p m),
and A=p^(h+1) F_N. Work in a p-adic splitting field with v(p)=1.
For an m-th root eta != 1 and a primitive p-th root xi, put
D=A(eta xi)-A(eta) and T=2+h+1/(p-1).
Then v(D)>=T, with equality precisely when
\[
 \mathcal L_p(1-\bar\eta^{-1})\ne0,\qquad
 \mathcal L_p(x)=\sum_{l=1}^{p-1}x^l/l\ \in\mathbb F_p[x].
\]
Here bars denote reduction into the residue field. At eta=1,
instead v(A(xi)-A(1))=h+1+1/(p-1).
In particular, whenever the **actual tame value** A(eta) has
valuation <=h+2, every point in its wild fiber has the same valuation
and normalized residue as that tame value. At eta=1 the corresponding
bound remains h+1. This is a one-digit extension of #40 for tame
nonidentity values, not a claim about the harmonic base polynomial
agreeing through that extra digit.

For nonidentity eta put t=v(A(eta)), an integer since the tame field is
unramified. If the finite logarithm above is nonzero, the contribution
of the full p-element fiber to v(Res(G_N,A)) is
\[
 \begin{cases}
 pt,&t\le h+2,\\
 t+(p-1)(h+2)+1,&t\ge h+3.
 \end{cases}
\]
Thus a sufficiently deep nonidentity fiber can change parity; grouping
by tame Frobenius orbit makes even-sized orbits harmless to parity.
This is an exact criterion conditioned on t and the finite logarithm,
not an unconditional witness for all degrees.

## Proof candidate

Write A(eta+Z)=sum c_j Z^j. From A'=p^(h+1)G_N,
\[
 j c_j=p^{h+1}[Z^{j-1}]\frac{(\eta+Z)^{mp}-1}{\eta-1+Z}.
\]
For eta!=1, c_1=0. The reduction of the rational expression as a
polynomial has a zero of order p at Z=0 because
X^(mp)-1=(X^m-1)^p modulo p, and eta-1 is a unit.
For j=p the coefficient on the right after the prefactor is
\[
 [Z^{p-1}]G_N(\eta+Z)
 =\sum_{l=1}^{p-1}\binom{mp}l\eta^{-l}
                  (-1)^{p-1-l}(\eta-1)^{l-p}.
\]
Divide by p and reduce, using
binom(mp,l)/p = (m/l) binom(mp-1,l-1) congruent to
m(-1)^(l-1)/l. This gives
\[
 \overline{c_p/p^{h+1}}
 =-\bar m(\bar\eta-1)^{-p}\mathcal L_p(1-\bar\eta^{-1}).
\]
Now substitute Z=eta(xi-1), with valuation 1/(p-1).
For 2<=j<p, integrality and the p-fold zero give term valuation
at least h+2+j/(p-1)>T. For p<j<2p, use valuation at least
h+1+j/(p-1)>T. For j>=2p, j/(p-1)-v_p(j) is at least
1+2/(p-1): check v_p(j)=0 or 1 directly; for v_p(j)>=2 use
j>=p^v and the fact that p^v/(p-1)-v increases with v.
Therefore only the j=p term can achieve T. If its reduction
vanishes, that term also has valuation >T; if not, it is the unique
lowest term and cannot cancel.

For eta=1 the reduction of G_N(1+Z) instead starts in degree p−1
with nonzero coefficient. Hence c_p/p^h is a unit. Terms j<p
have valuation at least h+2+j/(p-1), and the same bounds for j>p
give strict inequalities versus h+1+1/(p-1). Again the p-th term
is the unique minimum. The fiber comparison now follows by the
ultrametric inequality and t being an integer.

If t>=h+3 and the finite log does not vanish, the wild subproduct
over xi!=1 has normalized leading unit
(\overline{c_p/p^{h+1}} \bar\eta^p)^(p−1) over the tame residue
field, since the norm of xi−1 is p. Its contribution to the
normalized residue after taking the tame Frobenius orbit product
is 1. This does not constrain the normalized unit from A(eta)
itself.

## Replay and limits

Replay: node Yamamura/Research/ramified_tame_second_digit.js.
Hosted V8 exact BigInt: 14 cyclic field determinant comparisons,
for split and nonsplit tame fields and h>0 cases. Evaluate the
independent exact norm of A(z)-A(z^e), with z primitive dp-th and
e=0 mod p, e=1 mod d. The remaining finite-field gcd uses
X^(p-1) L_p(1-1/X) with no restriction to split roots.
Thirteen tests attained the predicted lower bound; sharpness fails
for m=3, p=11, d=3 where the tame gcd has degree 2, and the exact
norm valuation is 44 rather than 42. This checks the strict branch
of the criterion. It is not an example of a deep singular A(eta).
Standalone Node was not run.

Lean, cache, standard unit tests and repo verifier not run. The characteristic-p Frobenius factorization underlying the multiplicity of the geometric sum is kernel-checked in `Yamamura.Research.FrobeniusResultantCompression`. First remaining formal obligation: the explicit j=p Taylor coefficient and its finite-logarithm reduction. Next:
lake exe cache get; python3 -m unittest discover -s tests;
python3 scripts/verify.py.

The mathematical obstacle is to control the actual tame values
A(eta) and the possible zeros of the finite logarithm, or to find
an independent witness. This result adds a usable valuation bound
without requiring full mp-degree resultants. It does not prove the
universal pointwise claim.
