# Norm-one harmonic projection and a two-quotient half-row gate

Refs #1, #657, #667, #673, #675. Mathematical research for actual
constant-one inputs. No selected route or target changes.

## A scalar two-digit projection without a finite dilogarithm

Work at a prime \(p>3\) in the unramified quadratic extension \(K\) of
\(\mathbb Q_p\), with Frobenius \(\sigma\). Let \(w\ne1\) be prime-to-\(p\)
torsion of order dividing \(p+1\), so \(\sigma w=w^{-1}\).
Write \(t_w=w+w^{-1}\), \(h=(p-1)/2\), \(\epsilon_w=w^{(p+1)/2}\in\{1,-1\}\).
Then
\[
 R(w)=\frac{(1-w)^p}{1-w^{-1}}=-\epsilon_w(t_w-2)^h\in1+p\mathbb Z_p,
 \quad \lambda(w)=\frac{1-R(w)}p,\quad
 \Lambda(w)=-\frac{\log R(w)}p\equiv\lambda(w)+\frac p2\lambda(w)^2 \pmod {p^2}.
\]
The scalar formula follows from \((1-w)^2/w=t_w-2\), and \(R\equiv1\)
is Frobenius congruence. The logarithm is only used on \(1+p\mathbb Z_p\).

Write \(L_1=\sum_{1\le j<p}X^j/j\) and use
\(\ell_2=\sum_{1\le j<p}X^j/j^2\) in characteristic \(p\).
The finite Mirimanoff identity is
\[
 \tfrac12 L_1(X)^2+X^p\ell_2(X)+(1-X^p)\ell_2(1-X)=0\pmod p.
\]
See [Elbaz-Vincent and Gangl, On Poly(ana)logs I](https://www.maths.dur.ac.uk/users/herbert.gangl/polyanalogs.pdf)
for this finite-polylogarithm context. For a direct proof, use
\(L_1(X)=L_1(1-X)\bmod p\) from the symmetric binomial quotient,
\(L_1'=(1-X^{p-1})/(1-X)\), and \(\ell_2'=L_1/X\).
The displayed expression has zero derivative by cancellation. Its
degree is less than \(2p\), so only degrees 0 and \(p\) can remain and
its values at 0 and 1 both vanish.

The binomial coefficient expansion through \(p^2\) gives
\[
 L_1(w)\equiv\frac{1-w^p-(1-w)^p}{p}-p\ell_2(1-w)\pmod{p^2}.
\]
Indeed the coefficient correction is
\(B(X)=\sum_{j=1}^{p-1}H_{j-1}X^j/j=-\ell_2(1-X)\bmod p\);
differentiate both expressions using \(L_1(X)/(1-X)\) and check at 0.
Substituting Mirimanoff's identity and \(w^p=w^{-1}\) therefore gives
\[
 L_1(w)\equiv(1-w^{-1})\Lambda(w)+\frac{p\ell_2(w)}{w-1}\pmod{p^2}.
\]
The term \(w\ell_2(w)/(w-1)\) is anti-invariant mod \(p\), since
\(\ell_2(w^{-1})=w\ell_2(w)\). In particular
\[
 \operatorname{Tr}(wL_1(w))\equiv(t_w-2)\Lambda(w)\pmod{p^2}.
\]
Here every trace is the quadratic trace to \(\mathbb Q_p\), not its average.

For odd \(3\le n<p\), let \(x\ne1\) be norm-one \(n\)-torsion and
\(g=p-n\). Reflect the missing tail at \(p\) to get, for the actual
truncation or scalar constant \(c\),
\[
 \operatorname{Tr}\bigl(x F_{n,c}(x)\bigr)
 \equiv c\,t_x+(t_x-2)\Lambda(x)
 +\operatorname{Tr}\bigl(H_{g-1,1}(x)+pH_{g-1,2}(x)\bigr)\pmod{p^2},
\]
where \(F_{n,c}=c+\sum_{j=1}^nX^j/j\) and
\(H_{a,r}=\sum_{1\le j\le a}X^j/j^r\).
This is a **signed angular coordinate** on the quadratic stationary
packet, not just the leading reciprocal gcd. At a depth-one packet,
if the displayed scalar trace vanishes mod \(p^2\), the unit is
trace-zero, so the orbit norm has character \(-\chi_p(-1)\).
The simple residual factor of #671 is still needed. The actual
\(n=21,p=41\) has weighted trace first digit 21 and nonsquare orbit
unit. The shift \(c=1+28p\) puts the same depth-one packet on the
trace-zero line, with nonsquare orbit unit as predicted.

This projection does not extend to \(p^3\) merely by adding the
\(p^2\lambda^3/3\) logarithm term and the third short harmonic sum. At
\((n,p,d,t_x\bmod p)=(3,11,3,10)\) the exact trace mod \(11^3\) is
886, the naive formula 644. Their difference is \(2p^2\).

## Exact top norm-one residue criterion at \(p=kn-1\)

For even \(k\ge2\), odd \(n\ge3\), prime \(p=kn-1\), let
\(x=z^k\ne1\) with \(z\) in the norm-one torsion of order dividing \(p+1\).
Such a \(z\) exists for every \(n\)-torsion root. The exact root filter is
\[
 F_n(x)=1+\frac1n+\sum_{\xi^k=1}L_1(\xi z).
\]
The filter keeps exactly the first \(n-1\) harmonic terms and
\(x^n/n=1/n\) supplies the last. Consequently the **exact stationary
residue condition** is the field equation
\[
 1+1/n+\sum_{\xi^k=1}(1-(\xi z)^{-1})\lambda(\xi z)=0\pmod p,
\]
with the scalars recoverable from \(k\) powers of elements in the base
field lifted mod \(p^2\). Their sum is \(\lambda(x)\bmod p\), because
\(\prod_{\xi}(1-\xi z)=1-x\) and \(\prod_\xi R(\xi z)=R(x)\). The
weighted sum cannot in general be replaced by this unweighted one.

In the **half-row \(k=2\)**, choose \(z\) of odd order, and write
\(s=z+z^{-1}\), \(\lambda_-=\lambda(z),\lambda_+=\lambda(-z)\).
As \(p=2n-1\) one has \(1+1/n=3\bmod p\). The exact two conditions are
\[
 F_n(x)=0\bmod p
 \iff \lambda_-=\lambda_+=-3/2\bmod p
 \iff (s-2)^{p-1}\equiv(s+2)^{p-1}\equiv1+3p\bmod {p^2}.
\]
The first equivalence uses the nonsplit basis \(1,z^{-1}\), not an
average condition. For the second, \(p\equiv1\bmod4\), so
\(R(z)=-(s-2)^h\), \(R(-z)=(s+2)^h\). Both \(R\)'s lie in \(1+p\mathbb Z_p\),
where squaring is injective mod \(p^2\).
In particular the simpler single gate \(\lambda(x)=-3\bmod p\)
is necessary but **not sufficient on the actual strict-Q3 polynomial**:
at \(n=49,p=97\), it admits three traces \(16,41,60\); two have
primitive order 49. All three fail the separate conditions. In fact
both packets are units at this prime and the independent original
discriminant unit is nonsquare. However this prime choice is not a
universal witness: \(n=59^2=3481,\ p=6961=2n-1\) is an actual strict-Q3
counterexample to that selector. Both packets are units; the full
discriminant reduces to \(2349\equiv226^2\bmod6961\). At \(n=41^2,p=3361\)
the unit instead reduces to 803 and is nonsquare. All three checks
compare the log filter product with independent ordinary resultants.

The half-row angular projection is also dilogarithm-free:
\[
 \operatorname{Tr}\bigl(z F_n(x)\bigr)
 \equiv (1+1/n)s+(s-2)\Lambda(z)+(s+2)\Lambda(-z)\pmod{p^2}.
\]
The two dilogarithm terms are killed by the same trace because their
weights are opposite. Combine this \(A=\operatorname{Tr}(zF_n(x))\)
with the complementary \(B_1=\operatorname{Tr}(xF_n(x))\) from above.
The weights \(z\) and \(x=z^2\) are independent in the quadratic field,
and the determinant of the two-trace map on \(zF_n(x)\) in the basis
\(1,z\) is \(s^2-4\), a unit. In particular
\[
 4\,N(F_n(x))= A^2-\frac{(2B_1-sA)^2}{s^2-4}.
\]
At depth one evaluate this using \(A/p,B_1/p\bmod p\). Thus **the full
angular norm for the half-row case** is determined without a finite
dilogarithm, using two scalar Fermat powers and the complementary
harmonic traces. The determinant is a unit, so this also distinguishes
a vanishing second digit from depth one.

For \(k\ge4\) the corresponding possible lines
are \(w^{-1}K^{-}\bmod p\), with \(w=\xi z\) and \(K^{-}\) the
one-dimensional anti-invariant line. Two lines coincide exactly
when their ratio is \(\pm1\); hence the allowed lines span the
quadratic residue field. No nonzero linear projection can eliminate
**all these terms from inversion alone**. This does not assert that
the actual finite-dilogarithm values are independent; a further
actual distribution identity could still relate them.

## Verification and first gap

    python3 Yamamura/Research/check_norm_one_log_projection.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Exact arithmetic tests include 753 near-degree rows, the integer
resultant/41 lifts at (21,41), all 24 half-row trace representatives at
(49,97) with an independent full resultant, three actual Q3 full-unit
comparisons over 2,604 trace representatives, and 1,176 half-row
leading gate comparisons. The general filter is exercised at
k=2,4,6,8,10,12 (1,006 residue rows), with the p² projection repeated
at every tested k=2 input. Lean checks the additive anti-line cancellation,
trace algebra, polynomial characteristic-p endpoint argument, the
two-coordinate criterion, and norm reconstruction from two traces. The finite
polylogarithm and unramified
embedding linkages are written mathematics.

First remaining obligation: a pointwise argument must either eliminate the
simultaneous quotient constraints in an actual required sector, or use
the actual angular and residual sign to select a prime for every strict-Q3
prime square. No uniform prime-existence or nonsquare theorem follows
from the filter alone.
