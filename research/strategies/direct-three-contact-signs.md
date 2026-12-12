# Three-contact cancellation: stratification, exact signs, and a locally admissible pair

[Scope #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7653282231).
Extends the direct resultant jet of [#800](https://github.com/porarrirr/yamamura-conjecture/pull/800).
The ordered pair is the Hasse invariant of the trace forms with weights
\((A,(1-X)A)\), in that order. The key obstruction is an **actual**
strict-Q3 odd-square degree with local square determinant and Hasse
pair \((-,+)\) at a tame three-contact prime. This is not a
counterexample to the requirement at *all* cancellation sites.

## Factorization-free depth strata

Put \(G=(X^n-1)/(X-1)\) and \(A=L_n F_n\). Work at odd \(p\nmid n\).
The algebra cut out by \(G\) is étale over \(\mathbb Z_p\). A
contact means a geometric root of \(G\bmod p\) where \(A=0\bmod p\).
Write \(W,J(B),Q(B),R(B)\) for coefficients of orders \(0,1,2,3\)
of \(\operatorname{Res}(G,A+TB)\). Assume \(W\ne 0\).
Exactly three contacts means
\(p\mid\gcd(W,J(1),Q(1))\) but \(p\nmid R(1)\): the first nonzero
coefficient modulo \(p\) in the constant direction has order
equal to the number of geometric contacts.

Let \(S\) be the support of that gcd after stripping the full factors
supported on \(2nR(1)\). Use \(T|_S\) for the positive absolute
prime-power part supported on \(S\). This operation requires no
factorization: for integers, repeated gcd and division extracts the
part on a support represented by any integer with that radical.
Use a quotient of numerator and denominator parts for rationals and
write \(\operatorname{unit}_S(T)=T/(T|_S)\).

Over the unramified splitting extension let the three valuation
depths be \(d_1\le d_2\le d_3\), including repeated depths. Then
\[
 \min_{j=0,1,2}v_p J(X^j)=d_1+d_2,\qquad
 \min_{j=0,1,2}v_p Q(X^j)=d_1 .
\]
For \(J\), the minimum terms omit a maximal-depth contact; a
noncontact omission has higher valuation. Their residues after
division by the common minimal power of \(p\) have weights
\(x_i^j\), with \(x_i\) the three distinct nonzero contact roots.
For \(Q\), the minimum omissions are the pairs leaving a
minimum-depth contact. The weights are \((x_ix_k)^j\) for the
three possible pairs; their pairwise distinctness follows by
unit cancellation. In either case at least one coefficient is
nonzero and the three moment sums cannot all vanish by the
Vandermonde identity in the accompanying Lean module. This also
handles nonsplit contacts.

Set \(D_1=\gcd_j(Q(X^j))|_S\), \(D_{12}=\gcd_j(J(X^j))|_S\),
\(D_2=D_{12}/D_1\), and \(D_3=(W|_S)/D_{12}\). Consequently
\(v_p(D_i)=d_i\). Split \(S\) by the supports of \(D_2/D_1\) and
\(D_3/D_2\) into four strata, then restrict each \(D_i\) to its
own stratum. A single gcd with the original carrier is not
sufficient for extraction: its valuations can be just \(d_1\).

## Hasse products when the determinant is locally square

For a chosen stratum assume the determinant is a square at
each prime of the stratum. The two whole determinants agree as
local squareclasses because the twist ratio is
\(\operatorname{Res}(G,1-X)=n\), an odd square. Write
\(\Delta_3=\operatorname{disc}_u R(1-uX)\), using the untwisted
original \(R\). Modulo \(p\) the cubic is the product of
\(1-u x_i\) times a unit. Its discriminant represents the trace
discriminant character of the contact algebra: inversion of the
roots and scaling the leading coefficient change the discriminant
by a square. The whole unweighted trace determinant is
\(n^{n-2}\) (the sign is positive for odd square \(n\)).
Thus the unweighted regular block has the same quadratic
character as \(\Delta_3\).

For the component with either choice of weight, denote its own
coefficients by \(W_*,J_*,Q_*,R_*\), now in constant direction.
The twist changes no depth since \(X=1\) is excluded.
Write \((u/D)\) for Jacobi, extending to a rational unit by
multiplying numerator and denominator symbols. In each case the
following is the product of the Hasse invariants of this one
form over the chosen stratum:

* **All equal:** the common depth is even, and every local
  Hasse sign here is \(+\).
* **Low tie** \(d_1=d_2<d_3\): \(d_3\) is even. The unique high
  contact is rational by Frobenius invariance and its angular
  unit is that of \(W_*/J_*\). At odd \(d_1\) the odd block has
  dimension two. Its Hasse sign is the character of minus the
  determinant unit of the even block: cross terms have even
  exponent, and local squareness identifies the two unit
  characters. The product is
  \[
    \left(\frac{-\Delta_3 R_*\,\operatorname{unit}_S(W_*/J_*)}{D_1}\right).
  \]
  Even \(d_1\) contributes trivially without an extra filter.
* **High tie** \(d_1<d_2=d_3\): \(d_1\) is even and the
  unique low contact is rational. Here the angular unit of
  \(Q_*\) is that of \(R_* A_{*,1}\), where \(A_{*,1}\) is the
  value of the weight at this contact. The same two-dimensional
  odd-block argument gives
  \[
    \left(\frac{-\Delta_3\,\operatorname{unit}_S(Q_*)}{D_2}\right).
  \]
* **All strict:** every contact is rational by Frobenius
  invariance of its distinct depth. The three leading local
  squareclasses are those of
  \(X_1=Q_*/R_*, X_2=J_*/Q_*, X_3=W_*/J_*\).
  This follows from the unique minimal product in each jet,
  after writing the contribution of all the regular roots as
  a common unit. For \(r\) arbitrary strictly increasing
  depths, the same proof uses \(X_i=F_{r-i}/F_{r-i+1}\)
  where \(F_j=[T^j]\operatorname{Res}(G,A_*+T)\).
  The regular block has unit diagonal entries and trivial
  cross term with the contact block, because the latter's
  total valuation is even. Thus with \(X_i=D_i\eta_i\),
  \[
   \prod_{p\in S}\epsilon_p
    =\epsilon_2(\operatorname{diag}(D_1,\ldots,D_r))
      \prod_i\left(\frac{\eta_i}{D_i}\right).
  \]
  Indeed the local Hilbert formula multiplies the pairwise
  Hilbert symbols of the \(D_i\) by the unit characters
  \(\prod_i(\eta_i/p)^{\sum_{j\ne i}d_j}
     =\prod_i(\eta_i/p)^{d_i}\).
  By Hilbert reciprocity the product of the pairwise
  \(D_i\) symbols over \(S\) equals the dyadic Hasse sign
  (positive \(D_i\), and no support outside \(S\) and 2).
  For odd \(D_i\) the dyadic symbol is
  \((-1)^{(D_i-1)(D_j-1)/4}\).

## Exact obstruction and reproducibility

With normalized weight \(p^\nu F_n\),
\(\nu=\lfloor\log_p n\rfloor\), take
\[
  n=348232845^2=121266114336794025,\qquad p=103 .
\]
There are exactly three linear contacts, at \(58,59,72\bmod p\),
of depths \(2,1,1\). Their angular units are \(24,25,76\) and
the regular weight norm unit is \(71\). The determinant angular
unit is \(1\bmod p\), with even valuation 4. The first sign
is \((-71\cdot24/103)=-1\); twisting multiplies this by
\(((1-59)(1-72)/103)=-1\). Thus the **actual** pair is
\((-,+)\), not merely a constant-shift example. The normalization
does not change square classes or signs under the square determinant
assumption: the scale is a unit and the parity block has even
dimension. A second strict-Q3 anchor at \(2669695^2,p=71\)
gives \((-,-)\) with the same depth pattern and a locally square
determinant. They do not decide all-site simultaneous conditions.

Replay: `python3 Yamamura/Research/check_direct_three_contact_signs.py`
(python-flint). It uses Horner evaluation at precision \(p^3\), keeping
only indices divisible by \(p^{\nu-2}\), and a short modular
resultant for the exact regular angular unit. It additionally
compares the strict-depth product with direct odd Hilbert symbols
in 512 synthetic inputs of ranks 3, 4, 5, 7. The Lean results cover
the three-moment separation and even-total exponent parity; the
arithmetic application and reciprocity argument are given above.

Remaining: combine the stratum products with independent constraints
at other primes. Even a complete local ban on the ordered pair at
three contacts is impossible; requiring squareness at all sites, or
using independent nonsquareness away from a given site, is essential.
Higher ranks with repeated depths still need corresponding
depth-block extraction and sign analysis.

## Infinitely many actual strict-Q3 degrees retain this local pair

This obstruction is not isolated. Put \(p=103,\ s_0=348232845\),
\(M=\operatorname{lcm}(p-1,p^2-1,p^3-1)\), and let
\(\delta=M(s_0M^{-1}\bmod p)\), choosing the least nonnegative residue.
Take \(s_t=s_0p^t+\delta\) for positive multiples of six and
\(n_t=s_t^2\). These are odd squares with
\(n_t\equiv n_0\bmod pM\). For all sufficiently large \(t\), the
first three base-\(p\) prefix bands of \(n_t\) agree with those
of \(n_0\) and \(\lfloor\log_p n_t\rfloor=8+2t\).
Indeed \(p^{-2t}n_t\to n_0\) and \(n_0\) is strictly between the
adjacent third-prefix boundaries, since \(p\nmid n_0\).
At the three split Teichmüller roots the normalized value
modulo \(p^3\) depends only on these bands and is unchanged:
in the Horner formula the stride is a power of \(p\), hence
acts identically on a \((p-1)\)-st root of unity, and the
normalized constant is zero at precision \(p^3\).

The leading polynomial, of degree nine, is squarefree, with
factor degrees \(1,1,1,1,2,3\) including the root \(0\).
Thus all its nonzero roots have order dividing \(M\), and
the contacts are unchanged by \(n_t\equiv n_0\bmod M\).
The same congruence modulo \(pM\) fixes the regular resultant:
on the nonzero part of \((X-1)gP\) (where \(g\) is the
monic contact polynomial and \(P\) the monic leading polynomial),
all multiplicities are at most two, so \(X^{pM}=1\) in the
corresponding quotient. On the zero factor both large powers
are zero. Therefore the same divided remainder, and the
same regular unit, occur. The leading scalar power agrees
because \(n_t\equiv n_0\bmod p-1\).

The fractional parts of \(\log_2 n_0+2t\log_2 p\) are dense
along multiples of six, since \(p\) is odd and
\(\log_2 p\) is irrational. The additional term
\(\log_2(n_t/(n_0p^{2t}))\) tends to zero. Choosing a closed
subinterval in the interior of the Q3 logarithmic interval
gives infinitely many strict-Q3 \(n_t\) with exactly the
same local pair \((-,+)\) and square determinant at \(103\).
The individual anchor is known to be globally nonsquare:
at \(11\) its only contact is \(9\bmod11\), and the normalized
weight at that root is \(33\bmod121\), giving valuation one.
Nothing here claims that all members of the tower are square
at their other cancellation sites, or globally nonsquare.
