# Recover the two collision signs from directional Newton vertices

[Scope on #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7658392492),
mathematical exploration. Extends the unordered scalar depth
recovery of [#836](https://github.com/porarrirr/yamamura-conjecture/pull/836)
and the exact collision signs of [#693](https://github.com/porarrirr/yamamura-conjecture/pull/693).
The new vertices recover the **actual odd-depth root polynomial
and its angular norm**, not just the count of roots at each depth.
A homogeneous-depth special case packages both aggregate signs
on the complete collision support as two Jacobi symbols without
factoring that support. This does not establish their value for
every prescribed degree.

## Directional Newton vertices retain the geometric labels

Let \(n\) be an odd square, \(G=(X^n-1)/(X-1)\) of degree \(m=n-1\),
and \(A=L_nF_n\), or more generally an integral weight nonzero at
every root of \(G\). Put
\[
 K_j=[T^j]\operatorname{Res}_X(G,A+T),\qquad
 B_j(Y)=[T^j]\operatorname{Res}_X(G,A+T(Y-X)).
\]
Thus \(K_j\) is the leading \(Y^j\) coefficient of \(B_j\), even
when that scalar is zero. Work at odd \(p\nmid n\).
The finite unramified extension splitting \(G\) has uniformizer
\(p\) and all reductions of critical roots distinct. Write
\(A(z_i)=p^{d_i}u_i\) for the integral depths \(d_i\ge0\) and
units \(u_i\), and sort the depths in decreasing order.

Define \(s_j=\sum_{i>j}d_i\). Expanding the coefficient as a
sum over size-\(j\) sets of removed factors gives
\(v_p(K_j)\ge s_j\). If \(j=0,m\), or if \(d_j>d_{j+1}\),
the leading subset is **unique**: remove exactly the top \(j\)
roots, including all conjugates of each such root. Thus
\(v_p(K_j)=s_j\) at these vertices, no matter what cancels
between them; the lower convex envelope is the graph of \(s_j\).
At those same vertices the entire polynomial satisfies
\[
  p^{-s_j}B_j(Y)\bmod p
     =a_j\prod_{i\le j}(Y-\bar z_i),
  \qquad
  a_j=\overline{p^{-s_j}K_j}=\prod_{i>j}\bar u_i .
\]
All other subsets have higher valuation coefficientwise. There
is no need to factor the reduced stationary polynomial or solve
the roots in residue extensions. From two consecutive vertices
\(j<j'\), divide the two monic reduced polynomials to recover
the exact root polynomial of that depth stratum, and divide
\(a_j/a_{j'}\) to recover the product of its angular units.
This removes the pairing ambiguity that remains if one knows
only the scalar Newton polygon.

Call \(P_{\mathrm{odd}}(Y)\) the product of the strata of odd
depth, let \(r=\deg P_{\mathrm{odd}}\), and let \(U_{\mathrm{odd}}\)
be their accumulated angular product. These data can be
computed entirely in \(\mathbf F_p\) from the directional jets.
Repeated and arbitrarily large integer depths are allowed.

## Both original signs and the local square test

The two forms of #693 can be calculated as trace forms on the
étale algebra of \(G\) with weights \(A\) and \((1-X)A\).
The unweighted discriminant is \(n^{n-2}\) (positive for an odd
square \(n\)) and therefore rationally square. For a depth layer
of residue degree \(f\), its lattice is \(p^e\) times an
unramified unit trace form. The determinant of that unit
trace form is its angular norm times the unweighted trace
discriminant. Over all odd layers the unweighted factor has
character \(\chi_p(\operatorname{disc}P_{\mathrm{odd}})\):
either use the product of the discriminants of its irreducible
factors (cross-resultants occur squared), or the Frobenius
sign on the odd-depth root set.

Put \(U_{\mathrm{all}}=a_0\), the normalized full norm unit.
The local discriminant is square exactly when \(s_0\) is
even and \(\chi_p(U_{\mathrm{all}})=+1\). The ordinary tame
diagonal Hasse formula (see [Serre, *A Course in Arithmetic*,
Chapters III–IV](https://link.springer.com/book/10.1007/978-1-4684-9884-4))
now gives, for either determinant-squareclass,
\[
 \boxed{\;
 \epsilon_p(U)=
  \chi_p\!\left((-1)^{r(r-1)/2}
       U_{\mathrm{all}}^{\,r} U_{\mathrm{odd}}\,
                   \operatorname{disc}P_{\mathrm{odd}}\right),\qquad
 \frac{\epsilon_p(V)}{\epsilon_p(U)}
       =\chi_p(P_{\mathrm{odd}}(1)).
 \;}
\]
Indeed the diagonal unit in the odd block occurs with exponent
\(r-1\), and that in the even block with exponent \(r\); modulo
squares this is the full determinant's unit to exponent \(r\)
times the odd block unit. Twisting multiplies the latter by
\(P_{\mathrm{odd}}(1)\), and multiplies the full determinant unit
by \(G(1)=n\), a square. Take the discriminant of the empty
root set to be one. This computes both signs **at arbitrary
depth**, including collisions with some even-depth and some
odd-depth roots. Degree primes are not included; see #837
for a separate ramified calculation.

## Aggregate conditional test with an exact homogeneous-depth certificate

Partition the tame collision support by the geometric contact
count \(s\ge2\). From \(W=K_0\) remove powers of \(2n\).
The first nonzero scalar \(K_j\bmod p\) has index exactly
the number of contacts, by the product expansion. Thus put
\(C_s=\gcd(W,K_1,\ldots,K_{s-1})\), saturate its support in \(W\)
by repeated gcd with the square of the selected divisor, and
write the full part as \(W_{\ge s}\). Then
\(W_{=s}=W_{\ge s}/W_{\ge s+1}\) selects the entire integer
valuation at the block of exactly \(s\) contacts, without
listing its primes.

There is an exact **factorization-free certificate** that the
depths are homogeneous *within* each prime of this block, even
if different primes have different depths. Let
\[
    E_s=\gcd\bigl(W_{=s},\ \operatorname{content}_Y B_{s-1}(Y)\bigr).
\]
At a prime of the block let \(e\) be the least positive depth.
The coefficientwise valuation of \(B_{s-1}\) is **exactly** \(e\).
Indeed the minimal substitutions replace all but one contact,
leaving exactly one of depth \(e\) and all regular factors.
After dividing by \(p^e\) the initial polynomial is
\[
   K_s\bmod p \ \sum_{i:d_i=e}\bar u_i
               \prod_{k\ne i,\ k\ {\rm contact}}(Y-\bar z_k).
\]
At \(Y=\bar z_i\) only the \(i\)-th summand survives and it is
nonzero. Losing a second contact to a replacement of a regular
factor has strictly larger depth. Therefore \(v_p(E_s)=e\).
Since \(v_p(W_{=s})\ge se\) with equality exactly when all
contact depths equal \(e\), the equality
\[
                     W_{=s}=E_s^s
\]
certifies homogeneity at **every prime of this block together**.
It neither assumes the depths are one nor asks whether a
large modulus is squarefree.

Now suppose the local determinants at all the collision primes
are square, as in the scenario being tested. In a certified
homogeneous block of odd size \(s\), every depth is even, so
both products are \(+1\). In a certified block of even size
\(s\), a prime of even depth gives both signs \(+1\).
At an odd common depth the odd root polynomial is the full
contact polynomial. The angular norm of the contacts has the
same character as \(K_s\) because \(K_s\) is the regular
angular product, and the full unit is square by hypothesis.
The discriminants of \(B_s\) and of its monic reduction have
the same character since the leading-unit power is even.
The complete Hasse products of this block are therefore
\[
  \boxed{\quad
  \left(\frac{(-1)^{s/2}K_s\,\operatorname{disc}B_s}{E_s}\right),
  \qquad
  \left(\frac{(-1)^{s/2}B_s(1)\,\operatorname{disc}B_s}{E_s}\right)
  \quad}
\]
as **Jacobi**, not Legendre, symbols. The exponent \(e\) in
the denominator automatically counts odd depths and discards
even depths, so no extraction of a squarefree radical is needed.
All arguments are units at the included primes. If every block
is certified homogeneous, multiply the two symbols across
the even blocks. If the aggregate pair is not \((-1,+1)\),
the simultaneous local-square and two-sign scenario is
excluded, without separately checking the local square at
each prime or factoring the collision support. A mixed-depth
block can fail the equality and then needs the general local
Newton rule, or an additional grouping certificate.

### The exact even-block products without the square assumption

For an even \(s\) in a certified homogeneous block, one can also
recover the **actual** two Hasse products without assuming local
squareness. Write \(W_{\rm full}=K_0\) before removing the powers
of \(2n\), and let
\[
                    \mu_s=\left(\frac{W_{\rm full}/W_{=s}}{E_s}\right).
\]
At \(p\) in this block the normalized full norm unit is
\(W_{\rm full}/W_{=s}\) times the \(p\)-unit part of \(W_{=s}\).
The latter is a square modulo \(p\), since \(s\) is even and
all other prime exponents in \(W_{=s}=E_s^s\) are multiples of
\(s\). Consequently \(\mu_s\) is the product of the full norm
unit characters over the odd-depth primes of the block.
Multiplying **each** of the two boxed conditional symbols by
\(\mu_s\) gives the corresponding actual aggregate. Indeed the
angular norm of the odd block has character equal to the full
unit character times that of \(K_s\), whether or not the full
unit is square. In particular \(\mu_s=-1\) already refutes
local squareness at every collision prime, without factoring
\(E_s\). A positive \(\mu_s\) is not a converse.

### Exact two-contact aggregation at arbitrary and possibly mixed depths

There is no homogeneity requirement **at all** for the
two-contact block. First test whether \(W_{=2}\) is an integer
square. Otherwise some two-contact collision prime has odd
full valuation, directly refuting simultaneous local squareness.
If it is a square, the two depths at every prime of this block
have the same parity, even when their sizes differ. The
factorization-free modulus \(E_2\) still records the exact
minimum depth from the coefficient content of \(B_1\).
Its valuation is odd precisely when **both** contact depths
are odd; if both are even the Hasse pair is \((+1,+1)\).
Thus the two block Jacobi formulas for \(s=2\), and their
full-unit correction \(\mu_2\), apply verbatim in the mixed
case. The correction needs only the even prime exponents of
\(W_{=2}\), certified by its square test; it does not need
\(W_{=2}=E_2^2\). In particular this computes the actual two
aggregate Hasse signs on *all* two-contact colliders, or finds
an odd valuation, by integer operations without factoring.
It does not imply that either sign has a prescribed value.

For any \(s\), even if the whole block fails its homogeneity
test, the bad part may be separated without factoring:
\(W_{=s}/E_s^s\) has as support **exactly the nonhomogeneous
primes**. Saturate that support in \(W_{=s}\); its complement
and the corresponding part of \(E_s\) give the certified
homogeneous subblock. For \(s\ge3\) the nonhomogeneous
remainder still needs the general vertex rule or another
certificate selecting the odd labels.

## One aggregate sign ratio at all depths, without factoring

The full aggregate ratio \(\prod_p\epsilon_p(V)/\epsilon_p(U)\)
over any supplied tame support has a factorization-free formula
even when **no** depth homogeneity holds. Let \(W_{\mathcal S}\)
be the full part of \(W\) supported on the selected primes,
for instance the saturated complete collision block \(W_{\ge2}\).
Consider the integer matrix of multiplication by \(A\) in
the power basis of \(\mathbf Z[X]/G\). Let \(D_i\) be its
\(i\)-th determinantal divisor (the product of the first \(i\)
positive Smith invariants, with \(D_0=1\)). Set
\[
  C_j=\gcd(W_{\mathcal S},D_{m-j}),\qquad
  M_j=C_{j-1}C_{j+1}/C_j^2\quad(1\le j\le m),
  \qquad C_{m+1}=1 .
\]
At \(p\in\mathcal S\) evaluation at the distinct torsion roots
is a unimodular Vandermonde change over the unramified
splitting ring, and multiplication becomes diagonal there.
Consequently \(v_p(C_j)=s_j\), independently of any cancellation
in the scalar jets, and
\(v_p(M_j)=d_j-d_{j+1}\), with \(d_{m+1}=0\).
In particular each \(M_j\) is integral and only **Newton
vertices** can lie in its support. Every coefficient of \(B_j\)
is divisible by \(C_j\) and the leading normalized coefficient
is a unit at the primes of \(M_j\). Put
\(Q_j=B_j/C_j\) and \(\ell_j=K_j/C_j\). Then
\[
 \boxed{\quad
   \prod_{p\in\mathcal S}\frac{\epsilon_p(V)}{\epsilon_p(U)}
           =\prod_{j=1}^m\left(\frac{\ell_j Q_j(1)}{M_j}\right).
 \quad}
\]
Indeed, at each \(p\), the monic prefix of roots at vertex
\(j\) is \(Q_j/\ell_j\bmod p\), regardless of the prime-to-\(p\)
scalar in \(C_j\). A root at position \(i\) occurs in these
prefixes with total exponent
\(\sum_{j\ge i}(d_j-d_{j+1})=d_i\), yielding exactly its
odd-depth character. Quadratic symbols are unchanged by
inverting \(\ell_j\). Similarly
\(\prod_j(\operatorname{disc}Q_j/M_j)\) gives the product
of Frobenius-discriminant factors of the odd-depth root
sets; disjoint stratum crossing resultants are squares.

This formula requires no local-square assumption and does not
need a squarefree radical. For the exact complete collision
support, if the ratio is \(+1\), the required \((-1,+1)\)
pair is ruled out immediately, even at mixed depths. It
does not guarantee that the ratio is \(+1\) at all degrees.
The ratio formula alone does not evaluate the first sign;
the next reciprocity identity supplies it whenever all selected
valuations are even. A large
Smith calculation can be expensive; this is an exact
factorization-free reduction, not a complexity claim.

### Both aggregate signs at arbitrary depth when the support norm is square

The remaining first sign also has a factorization-free
formula if \(W_{\mathcal S}\) is a square integer, i.e. all
selected rational valuations are even. If it is not a square,
an odd valuation already refutes simultaneous local squareness.
Let \(D'_i=C_{i-1}/C_i\) and define \(h_i\in\{0,1\}\) by
\((-1)^{h_i}=(-1/D'_i)\), a Jacobi symbol. Let \(h=\sum_i h_i\)
as an ordinary integer. With the normalized polynomials and
leaders above, the exact product of first Hasse signs is
\[
 \boxed{\quad
   \prod_{p\in\mathcal S}\epsilon_p(U)
    =(-1)^{h(h-1)/2}
       \prod_{j=1}^{m}
          \left(\frac{\ell_0\ell_j\,\operatorname{disc}Q_j}{M_j}\right).
 \quad}
\]
Multiply by the previous ratio to obtain the second product.
This uses even total **valuation**, not a square angular unit.

Here is the reciprocity correction that makes this possible.
The angular character of the first \(j\) roots is the
character of \(a_0/a_j\); across \(j\) it is weighted by the
gap \(d_j-d_{j+1}\) to keep odd depths. At \(p\), the ratio
\(a_0/a_j\) differs from \(\ell_0/\ell_j\) by the \(p\)-unit
part of \(C_0/C_j\). The exponent with which a distinct
\(p'\) enters this omitted factor, after summing over \(j\),
is exactly
\[
 \sum_j(d_j(p)-d_{j+1}(p))\sum_{i\le j}d_i(p')
             =\sum_i d_i(p)d_i(p').
\]
It is symmetric in \(p,p'\). Quadratic reciprocity turns the
whole omitted ordered-pair product into sign exponent
\(\sum_{p<p'}\delta_p\delta_{p'}x(p)\cdot x(p')\), where
\(x_i(p)=d_i(p)\bmod2\) and \(\delta_p=(-1/p)\) in bits.
The local tame Hasse prefactor contributes
\(\sum_p\delta_p\binom{|x(p)|}{2}\). For the binary quadratic
form \(Q(x)=\sum_{i<j}x_ix_j\), polarization on even-weight
vectors is the dot product, since the product of the two
weight parities vanishes. Each \(x(p)\) is even-weight here.
Thus these two contributions combine to
\(Q(\sum_p\delta_p x(p))\). The coordinates of that sum are
exactly the bits \(h_i\), so the total sign is
\((-1)^{h(h-1)/2}\). This proves the formula. A synthetic two-prime control at
11 and 19 uses distinct even-weight depth vectors with odd dot
product, so both the reciprocity and polarization corrections
are actually exercised. An actual Smith computation checks
the ratio and first sign for the two degree-25 controls.

Taking \(\mathcal S\) to be the saturated collision support
now supplies a single exact factorization-free diagnostic
at arbitrary depths: either an odd valuation is detected, or
both actual aggregate Hasse signs are determined. If the
pair differs from \((-1,+1)\), the simultaneous scenario is
excluded. If it agrees, the separate angular-square conditions
at every collision prime may still fail. Neither this criterion
nor its odd-depth recovery proves the exclusion at all degrees.

## Exact controls

* At the actual degree 25, the complete first-jet gcd is 31
  and the saturated valuation there is two. The two directed
  jets recover \(P_{\rm odd}=(Y-2)(Y-4)\). The unshifted
  local determinant is nonsquare, with pair \((+,-)\).
  The derivative-preserving shift in #695 is not an actual
  harmonic input: its local class at 31 is represented by the
  small shift \(124L_{25}\bmod31^2\). On that representative,
  the exact integer scalar and directional resultants give
  a square unit and pair \((-,+)\), also reproduced directly
  by the two conditional Jacobi numerators with denominator
  31, recovered by the content of the linear directional jet.
  The full-unit Jacobi correction is negative for the actual
  unshifted polynomial and positive after the shift, so it
  independently rejects all local squares in the unshifted block. The previously proved full-support CRT benchmark in
  #695 therefore remains a sharp limitation, not a refutation
  of the actual polynomial.
* At the actual strict-Q3 \(n=(41\cdot95941603)^2\), \(p=83\),
  independent normalized sums through precision \(83^3\)
  recover depths \(2,1,1,2\) at roots \(9,75,37,31\) and
  angular units \(67,23,33,24\), with exact regular product
  \(49\bmod83\). The vertex indices on the contact algebra
  are \(0,2,4\). The first nontrivial vertex removes the even
  pair \((9,31)\); division at the last vertex yields
  \(P_{\mathrm{odd}}=(Y-75)(Y-37)\). The actual local
  determinant is square (depth six and unit 51) and the
  recovered pair is \((-,+)\), agreeing with
  [#822](https://github.com/porarrirr/yamamura-conjecture/pull/822).
  The higher coefficients of the regular factor cannot
  enter those initial vertices, so the replay assembles only
  the four actual local contact factors and their independently
  computed common regular unit; it does not expand the enormous
  full bivariate resultant. Dropping the even-depth labels
  here is essential: its exact valuation-six group fails the
  homogeneous-depth test, since \(83^6\ne83^4\).

* At the actual \(5^{378}\), \(p=19\) there is one degree-two
  orbit \(X^2+15X+1\), containing two odd-depth roots. The
  independent normalized digit is \(17+12X\), regular unit is
  9, and the full unit is 12, nonsquare. The discriminant of
  the odd polynomial is a nonsquare in \(\mathbf F_{19}\),
  so the Frobenius factor in the formula is essential. The
  resulting normalized pair is \((-,-)\); scaling back by the
  common clearing unit cannot change these signs at even norm
  valuation. Synthetic homogeneous depths 2, 3 and 4 further
  verify that the gcd modulus is the full depth power, not
  its radical, and that Jacobi weighting keeps only the odd
  common depths. Mixed pairs of depths (1,3) and (2,4)
  independently check the two-contact exception to homogeneity.

Replay `python3 Yamamura/Research/check_directional_newton_hasse_jets.py`
with Python-FLINT and `python3 scripts/verify.py`. The Lean
module checks the polynomial pair identities, even-rank
parity and actual residue signs. The Newton, trace-form and
factor-free statements are written proofs, not claimed as Lean
formalizations. Target, result, proof graph and verifier unchanged.
