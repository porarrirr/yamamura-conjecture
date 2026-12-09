# Full local jets do not distinguish the square multinorm locus

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7563280219)),
#465–#474. Exploration; candidate obstruction argument.

Let \(n>1\) be odd, \(\Psi_n=(X^n-1)/(X-1)\), and
\[
\mathcal R_n(P)=\operatorname{Res}(\Psi_n,P)
 =\prod_{1<d\mid n}N_{K_d/\mathbb Q}(P(\zeta_d)),\qquad
 K_d=\mathbb Q(\zeta_d).
\]
For \(A=L F_n\) with \(L=\operatorname{lcm}(1,\ldots,n)\), we have
\(F_n'=\Psi_n\) and the leading coefficient of \(F_n\) is \(1/n\), so
\[
\mathrm{disc}(F_n)=(-1)^{n(n-1)/2}n\,L^{1-n}\mathcal R_n(A).
\]
For an odd square degree the prefactor is a rational square.
We do **not** assert this relation for \(\mathrm{disc}(P)\) of
a perturbed polynomial: its derivative need not be \(L\Psi_n\).

**Finite-jet obstruction.** Let \(A\in\mathbb Z[X]\) have degree
\(n\) and \(\mathcal R_n(A)\ne0\). Let \(S\) be any finite set of
rational primes and \(k_p>0\) arbitrary. If
\(\mathcal R_n(A)\in\mathbb Q_p^{\times 2}\) for every \(p\in S\),
there are integral polynomials \(P_+,P_-\) of degree \(n\) with
the same constant and leading coefficient as \(A\), both
coefficientwise congruent to \(A\bmod p^{k_p}\) for every \(p\in S\),
such that \(\mathcal R_n(P_+)\) is a nonzero square and
\(\mathcal R_n(P_-)\) has an odd prime valuation.
Conversely, if a local norm is nonsquare, nonzero squareclasses
are locally constant, so sufficiently precise congruence there
precludes a square-norm mimic.

This concerns **all** simultaneous coefficient jets at the
selected primes, not just dyadic moments or traces in odd-degree
relative fields. In particular it covers every odd square Q3
degree (whether prime power or composite) whenever its selected
primes are locally blind to the actual rational squareclass.
It is not an obstruction to an argument using the exact harmonic
coefficients to force a direct local witness at a new prime.

## 1. Compress to distinct cyclic prime-power fields

Write \(n=\prod_{i=1}^r q_i^{e_i}\) and \(K_i=K_{q_i^{e_i}}\).
The \(K_i/\mathbb Q\) are even cyclic and have unique maximal
real index-two subfields \(L_i\). Start with
\(\alpha_d=A(\zeta_d)\). Retain as pivot factors the \(r\) fields
\(K_i\). For every nonpivot \(d>1\), assign it to any \(i\) with
\(q_i\mid d\), set \(b=v_{q_i}(d)\), and take
\[
C_d=N_{K_d/K_{q_i^b}}(\alpha_d)\in K_{q_i^b}\subset K_i .
\]
Then \(N_{K_i/\mathbb Q}(C_d)=N_{K_d/\mathbb Q}(\alpha_d)^{q_i^{e_i-b}}\);
the exponent is odd. Put
\(Y_i=\alpha_{q_i^{e_i}}\prod_{d\mapsto i} C_d\).
The product of rational norms of the \(Y_i\) has the same
rational and local squareclasses as \(\mathcal R_n(A)\).
If \(Y'_i\) approximate \(Y_i\) and have square product norm,
keep all nonpivots and set
\(\alpha'_{q_i^{e_i}}=Y'_i/\prod_{d\mapsto i} C_d\).
The full tuple has square product norm, by the same odd-index
identity. Thus at the rational tuple stage **only the maximal
prime-power conductors need be perturbed**. No assertion of a
cyclic Galois group for a composite cyclotomic field is being used.

## 2. Local square roots lift to the real subfield multinorm

For \(F=\mathbb Q_p\) write \(K_{i,F}=K_i\otimes F\), and let
\(U_i=N_{K_{i,F}/F}(K_{i,F}^\times)\); likewise for \(L_i\).
For each \(p\in S\) choose \(s_p\in F^\times\) with
\(s_p^2=\prod_iN_{K_{i,F}/F}(Y_i)\). We show
\(s_p=\prod_iN_{L_{i,F}/F}(D_{i,p})\) for local elements \(D_{i,p}\).
Use [local Artin reciprocity](https://www.jmilne.org/math/CourseNotes/CFT.pdf),
Theorem I.1.1: the norm subgroup of a finite
abelian local field extension is the kernel of the corresponding
Artin map; the subgroup for a compositum is the intersection
of the subgroups for its constituents. For a product of
completions of a globally abelian field the norm image is the
same as that of any one completion.

* If \(p\nmid n\), let \(f_i=\operatorname{ord}_{q_i^{e_i}}(p)\).
  The norm group consists of arbitrary units and valuations
  divisible by \(f_i\). For \(L_i\) the residue degree is
  \(f_i/\gcd(f_i,2)\), since the cyclic decomposition group
  contains the order-two group exactly when \(f_i\) is even.
  The image product from the \(K_i\)'s has valuation modulus
  \(g=\gcd_i f_i\). From \(g\mid 2v_p(s_p)\) we obtain
  \(g/\gcd(g,2)\mid v_p(s_p)\), and this is precisely the gcd of
  the \(L_i\) residue degrees (check each prime valuation of the
  gcd, subtracting one from each positive \(2\)-valuation).
* If \(p=q_i\) and \(r=1\), the local Artin image of \(s_p\) in the
  cyclic group of \(K_i\) has order at most two. Its image in the
  quotient for \(L_i\) is trivial, which is the norm test.
* If \(p=q_i\) and \(r>1\), the norm from the totally ramified
  \(K_i\) contains \(p\) (norm of \(1-\zeta_{p^{e_i}}\)); any
  other \(K_j\) supplies every local unit because it is unramified.
  Their product is all of \(F^\times\), as is the norm product
  from the \(L_j\)'s, which contains it.

Because \(N_{K_i/F}(D)=N_{L_i/F}(D)^2\), the local tuples
\(Z_i=Y_i/D_{i,p}\) have norm product 1.

## 3. Explicit weak approximation on the remaining norm-one tuples

Let \(n_i=N_{K_{i,F}/F}(Z_i)\), so \(n_i\in U_i\) and
\(\prod n_i=1\). We route them by pairwise transfers
\(t_{ij}\in U_i\cap U_j\) with \(t_{ij}=t_{ji}^{-1}\) and
\(\prod_j t_{ij}=n_i\).

For valuations, write \(U_i\)'s valuation modulus as \(f_i\)
(where \(f_i=1\) for the one ramified index, if present).
Put \(g=\gcd_i f_i,\ f'_i=f_i/g,\ v'_i=v_p(n_i)/g\), and take
integers \(c_i\) with \(\sum_i c_i f'_i=1\) by Bézout. The
antisymmetric transfer
\[
t^{\mathrm{val}}_{ij}
 =g\big(c_j f'_j v'_i-c_i f'_i v'_j\big)
\]
is divisible by both \(f_i,f_j\) and has \(i\)-th row sum
\(v_p(n_i)\). Thus \(p^{t^{\mathrm{val}}_{ij}}\) is admissible:
each \(U_i\) splits as its valuation subgroup generated by
\(p^{f_i}\) times its unit subgroup, including the ramified
case by the norm of \(1-\zeta\) above. For units choose a hub
whose norms contain every unit (any unramified index) and simply
send each other unit to the hub; the row products agree since
the units multiply to one. If there is only one index no
transfer is needed. Real places, if desired for rational
approximation, use the same hub argument with all norm images
equal to the positive reals and set no sign restriction on
the \(L_i\) norms.

The \(K_i,K_j\) are linearly disjoint over \(\mathbb Q\), and
\(M_{ij}=K_iK_j\) is abelian. Over \(F\) the image of
\(N_{M_{ij,F}/F}\) is exactly \(U_i\cap U_j\) by the compositum
version of local reciprocity (also at the real place). Hence
choose a local \(B_{ij,p}\) of norm \(t_{ij}\) for \(i<j\).
Its norms to \(K_i,K_j\), the latter inverted, implement the
transfer with **global product norm identically 1** as a
rational map by transitivity. Divide \(Z_i\) componentwise by
these transfer elements. Now each component has norm one.
Cyclic Hilbert 90 writes it as \(W_{i,p}/\sigma_i(W_{i,p})\)
for any generator of \(\operatorname{Gal}(K_i/\mathbb Q)\).
Here cyclic Hilbert 90 is for \(K_i\otimes F\): at a split
place it follows by solving around the cycle of components,
applying field Hilbert 90 for the stabilizer on one component.

Apply ordinary additive weak approximation in \(L_i\), \(M_{ij}\)
and \(K_i\), respectively, to approximate all local parameters
\(D_{i,p}, B_{ij,p}, W_{i,p}\) by nonzero global parameters
\(D_i,B_{ij},W_i\). This uses only that each number field is a
rational vector space and its base change is a product of the
completions. Form the global \(Y'_i\) by multiplying the same
parameter expressions. They approximate \(Y_i\) to arbitrary
precision, and their product norm is exactly
\((\prod_i N_{L_i/\mathbb Q}D_i)^2\) by Hilbert 90, norm
transitivity, and the degree-two norm identity. This proves
the needed weak approximation directly, not by assuming it
for an arbitrary multinorm torus.

## 4. Lift to integer polynomials with fixed endpoints

The rational cyclotomic CRT identifies
\(\mathbb Q[X]/(\Psi_n)\) with \(\prod_{1<d\mid n}K_d\).
For the global square tuple let \(B\) be its unique polynomial
representative of degree \(\le n-2\). By continuity of this
rational linear inverse at the finitely many primes (even
the ramified ones), demand \(B\equiv A\bmod (\Psi_n,p^{k_p})\)
in the \(\mathbb Z_p[X]/(\Psi_n)\) lattice. Its coefficients
are integral at the selected primes. Choose a positive common
denominator multiplier \(m\equiv1\bmod\prod_{p\in S}p^{k_p}\).
The scaled class \(mB\) has an integral representative and
still has square product norm because the total degree is
\(n-1\), even. It still matches the congruences.
Since \(X^{-1}\equiv-(1+X+\cdots+X^{n-2})\bmod\Psi_n\),
take \(P_+=A+X R\), where \(R\) is the integral
degree-\(\le n-2\) remainder of \(X^{-1}(mB-A)\).
This preserves the constant and leading terms exactly.

For the opposite perturbation choose any prime \(\ell\notin S\)
with \(\ell\equiv1\bmod n\), by Dirichlet. The nonidentity
\(n\)-th roots lift uniquely to distinct roots modulo
\(\ell^2\), with unit pairwise differences. Interpolate a
class taking value \(\ell\) at one root and value 1 at all
others. Its norm is \(\ell\pmod{\ell^2}\). Choose the same
interior correction \(X R\) to have this class modulo \(\ell^2\)
and to vanish coefficientwise modulo \(p^{k_p}\) for \(p\in S\),
using the integer CRT. This gives \(P_-\).

## 5. A global necessary structure for the actual square hypothesis

For each cyclic real prime-power field \(L_i\), let \(f_i^+(p)\)
be the unramified residue degree at \(p\ne q_i\) and set
\(f_i^+(q_i)=1\). Then \(p^{f_i^+(p)}\) is a **global** norm
from \(L_i\). For \(p=q_i\), use the relative norm of
\(1-\zeta_{q_i^{e_i}}\) down to \(L_i\), of absolute norm
\(q_i\). Otherwise, it is a local norm at \(p\) by the
unramified residue degree and at every other unramified
finite place because it is a unit. It is positive at real
places. At \(q_i\), the local Artin image is trivial because
\(p^{f_i^+(p)}\equiv\pm1\bmod q_i^{e_i}\) and the real
subfield kills \(-1\); equivalently use the product formula
for Artin symbols. Now apply [the cyclic Hasse norm theorem](https://doi.org/10.1112/blms.12978).

Consequently the positive rational product-norm group from
the \(L_i\)'s is **exactly** the set of positives with \(p\)-valuation
a multiple of \(\gcd_i f_i^+(p)\) at every \(p\). Necessity of
the divisibilities follows locally; for sufficiency take
Bézout separately at each prime dividing numerator or
denominator and multiply the corresponding global norm
representatives, allowing inverses. In particular if the
**actual** \(\mathcal R_n(A)\) is square, real-field elements
\(D_i\in L_i^\times\) can be chosen globally with
\[
\prod_i N_{L_i/\mathbb Q}(D_i)=\sqrt{\prod_iN_{K_i/\mathbb Q}(Y_i)},
\qquad
\prod_i N_{K_i/\mathbb Q}(Y_i/D_i)=1 .
\]
Indeed the valuation conditions on the square root are
exactly those already checked locally in §2. This conclusion
does not require a global Hasse theorem for a noncyclic
field or any global representation of the pair transfers.

In the prime-power case, cyclic Hilbert 90 now gives the
exact equivalence
\[
\mathcal R_n(A)\ \text{square}\quad\Longleftrightarrow\quad
Y_1=D_1\,W/\sigma_1(W),\qquad
D_1\in L_1^\times,\ W\in K_1^\times .
\]
It is not merely an approximation: a square hypothesis
forces the actual relative real norm of \(Y_1\) to have the
form \(D_1^2\cdot N_{K_1/L_1}(W)/\sigma_1(N_{K_1/L_1}(W))\).
Whether the exact harmonic expression can have this form
remains open. No control of the heights or prime support
of the chosen elements \(D_i,W\) is claimed.

## 6. Exact Q3 replay and remaining obligation

At the actual \(n=25\), the 830-bit norm is nonsquare.
The replay retains all coefficients modulo \(2^{16}53^4\)
and both exact endpoint coefficients. It constructs a
23161-bit square norm by an explicit local Hilbert 90
projector and exact cyclotomic CRT, and a second mimic
with norm \(101\bmod101^2\). Both mimic polynomials are
different from the harmonic polynomial. No degree frontier
or unconditional theorem on the harmonic coefficients changes.

Run the exact replay with SymPy 1.14.0 and python-flint 0.9.0:
`python3 Yamamura/Research/check_square_multinorm_approximation.py`.
Lean checks the antisymmetric Bézout transfer, its
divisibility, and the odd-index exponent identity in
`Yamamura.Research.SquareMultinormTransfer`; the
number-field, approximation and CRT arguments above are
paper proofs, not represented as checked Lean declarations.

The missing main obligation is to use **exact** harmonic
coefficient relations or a global bound to force a prime
where the actual rational norm is locally nonsquare.
Merely increasing the precision at already blind primes
and extracting more relative characters from their jets
cannot settle that obligation by itself. This conclusion
does not rule out a uniform moving-prime proof, a global
valuation argument using the actual coefficients, or an
arithmetic height argument separating the actual polynomial
from all square-norm mimics.

## Lean verification status

`Yamamura.Research.SquareMultinormTransfer` compiles under Lean 4.36 and is kernel-checked: normalized Bézout transfer rows `∑(cⱼfⱼvᵢ − cᵢfᵢvⱼ) = vᵢ` routing zero-sum valuation vectors along pairwise norm intersections, transfer antisymmetry and divisibility `fᵢfⱼ ∣ transfer`, and odd-index square multipliers `x^(2a+1) = x·(x^a)²`. Registered as graph node `square-multinorm-transfer-input`. Class-field, weak approximation, and CRT proofs remain unformalized.
