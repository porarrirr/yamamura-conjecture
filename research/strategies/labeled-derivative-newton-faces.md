# Tame critical labels and angular units from a derivative pencil

Refs #1 (target, exploration; scope #1 comment 7558315164), #236 (local return
maps), #257/#288 (deep disks and signs, including wild complement), #378/#387/#391
(alternative finite étale filtrations), #396 (actual wild shells), #455 (unlabeled
above-degree derivative Newton polygon), #459 (projected large-prime norm mass).
Primary role: mathematical research. The pointwise target is an odd valuation
**or** a negative normalized unit for each remaining third-quarter odd square.

## 1. Which eigenvalues come from the deep pairs?

Write \(F=F_n\), \(G=F'_n=1+X+\cdots+X^{n-1}\), and \(P=nF\), which is monic.
Assume \(n>1\) is odd and \(p\) is an odd prime not dividing \(n\).
Normalize \(v_p(p)=1\). A nonidentity \(n\)-th root \(\zeta\) in the residue
field closure lifts uniquely to a root of unity \(z\) in an unramified
extension, \(G(z)=0\). Put \(a=v_p(F(z))\) and \(u=\overline{p^{-a}F(z)}\).
The value is finite: at a prime over a Bertrand prime \(n/2<\ell\le n\),
one has \(\ell F(z)\equiv z^\ell\ne0\). Set
\[
 b_\zeta=-2G'(\zeta)u=\frac{-2n u}{\zeta(\zeta-1)}.
\]

A label is deep if \(a\ge1\) for \(p\ge5\) or \(a\ge3\) for \(p=3\).
The expansion of \(F(z+x)\) has no linear term, quadratic unit
\(G'(z)/2\), and \(j\)-th coefficient of valuation at least
\(-v_p(j)\) for \(j\ge3\), by integrating the expansion of \(G\).
Since \(v_p(j)/(j-2)\le1/(p-2)\), the segment from \((0,a)\) to
\((2,0)\) lies strictly below every point with \(j\ge3\) when
\(a/2>1/(p-2)\). The inequality follows from \(p^t-2\ge t(p-2)\)
when \(p^t\mid j\). Thus there are precisely two roots at depth \(a/2\).
Conversely, every root \(\alpha\) with \(v_p(G(\alpha))>1/(p-2)\) lies in
such a disk: if \(v_p(\alpha)<0\) the leading term of \(G\) gives a negative
valuation. Otherwise its residue is a simple zero of \(G\), and
\(v_p(G(\alpha))=v_p(\alpha-z)\). Past the cutoff all higher Taylor terms
have valuation greater than that of the quadratic term, hence
\(a=2v_p(\alpha-z)\). This uses no classification of the other roots.
For \(p>n\) all coefficients in the Taylor expansion are integral, and
the entire positive spectrum is deep.

Fix \(\pi=\sqrt p\) over the unramified field. Reducing
\(\pi^{-a}(\alpha-z)\) gives the two square roots of \(-2u/G'(\zeta)\).
Thus the two scaled eigenvalues of \(G(C)\), where \(C\) is the
companion of \(P\), have residues \(\pm\sqrt{b_\zeta}\) at depth \(a/2\).
Let \(h_a(T)\) be the monic polynomial of the actual distinct labels at
depth \(a\), with \(m_a=\deg h_a\). The label sets are Frobenius-stable.

## 2. Labeled Newton faces: two recoveries

Take \(T\) Gauss-valued, with residue transcendental, and the pencil
\(Q_\phi(Y,T)=\det(YI-\phi(C,T)G(C))\). The multipliers below have
valuation zero at integral roots, or at all roots. The linear multiplier
only moves nonintegral roots farther into negative valuation. For a deep
face with endpoints at \(Y\)-indices \(l,r\), normalize the coefficients
on its line by the predicted powers of \(\pi\), reduce, and divide by the
normalized coefficient at \(r\). Only products containing every
lower-valuation root and the chosen members of this face can contribute
on the supporting line. The lower-valuation roots give a common nonzero
factor, even when their residues or leading coefficients coincide.
After removing \(Y^l\), the face is exactly
\[
 \prod_{h_a(\zeta)=0}\big(Y^2-b_\zeta\phi(\zeta,T)^2\big).
\]
Coefficients at the even offsets used below normalize by integral powers
of \(p\), even when the root depth is half-integral.

**Linear pencil.** Use \(\phi(X,T)=X-T\) and put \(U=Y^2\).
The face constant coefficient is \(S(T)=c h_a(T)^2\) with
\(c=(-1)^{m_a}\prod b_\zeta\ne0\). Write \(D(T)\) for the coefficient of \(U\).
At \(T=\zeta\) precisely the term omitting the factor of that label
survives: \(D(\zeta)=-c h_a'(\zeta)^2/b_\zeta\).
Recover \(h_a=\operatorname{monic}(S/\gcd(S,S'))\) and
\[
 b_a=-c(h_a')^2D^{-1}\pmod{h_a}.
\]
This works even if several labels have exactly the same \(b_\zeta\).
No cyclotomic or local factorization is required.

**Moment pencil.** Use \(\phi(X,T)=(1-T\Theta(X))^k\), where
\(\Theta(X)=X\) at \(p>n\), and \(\Theta(X)=X/(1+pX^{2n})\) otherwise.
At integral roots \(\Theta(\alpha)\) reduces to \(\bar\alpha\).
A nonintegral root has \(v_p(\alpha)\le-1/n\), by the Newton polygon
of a degree-\(n\) polynomial. Hence \(v_p(1+p\alpha^{2n})=1+2n v_p(\alpha)<0\)
and \(v_p(\Theta(\alpha))=-1-(2n-1)v_p(\alpha)>0\). Thus this operator
is defined at every root and its twist never changes the Gauss valuations.
At \(T=0\) the multiplier is 1 at every root, so the Newton vertices
are still at the same indices with nonzero normalized constant terms.
In particular the normalized pivot at \(r\) is invertible modulo \(T^n\).

Take \(2k=n-1\) at \(p>n\), or \(2k=p^s-1\ge n-1\) otherwise.
All the binomial coefficients through order \(n-1\) are units (in the
second case they are \((-1)^j\) modulo \(p\) by the geometric series
identity). The negative of the normalized coefficient at \(Y^{r-2}\),
divided by the normalized pivot, is
\[
 A_a(T)=\sum_\zeta b_\zeta(1-T\zeta)^{2k}.
\]
Divide the first \(2m_a\le n-1\) coefficients by their known binomial
and sign multipliers to get \(M_j=\sum_\zeta b_\zeta\zeta^j\).
The \(m_a\)-by-\(m_a\) moment Hankel matrix has determinant
\((\det V)^2\prod b_\zeta\ne0\) for the Vandermonde \(V\) on the distinct
centers. Solve the recurrence with right side
\(-(M_{m_a},\ldots,M_{2m_a-1})\) to recover \(h_a\).
The polynomial part \(B(T)\) of
\(h_a(T)\sum_{j=0}^{m_a-1}M_j T^{-j-1}\) satisfies
\(B(\zeta)=b_\zeta h_a'(\zeta)\); thus \(b_a=B(h_a')^{-1}\bmod h_a\).
The pivot and one neighbor suffice on each face, using a truncated
series even when the formal degree of the pencil is high.
For the direct sign calculation one can omit the final recovery of \(b_a\):
\[
 \operatorname{Res}(h_a,b_a)=\frac{\det(M_{i+j})_{0\le i,j<m_a}}
                                  {\mathrm{disc}(h_a)}.
\]
Indeed the discriminant is the square of the unweighted Vandermonde
determinant. This turns the local unit obstruction into a weighted
Hankel determinant rather than a conductor norm.

## 3. A complete signed local criterion, also below the degree

Let \(2M=2\sum m_a\) and write \(q_{2M}\) for the \(Y^{2M}\) coefficient
of the untwisted \(\det(YI-G(C))\). The deep eigenvalues have strictly
higher valuation than any other. There is therefore a unique minimal
product in \(q_{2M}\): \((-1)^{n-2M}\) times the product of all the other
eigenvalues. If \(\mathrm{ac}_p\) denotes the nonzero residue after
removing the exact \(p\)-power, then
\[
 v_p(\mathrm{disc}P)=v_p(q_{2M})+\sum_a a\,m_a,\qquad
 \mathrm{ac}_p(\mathrm{disc}P)=
 (-1)^{n(n-1)/2+n-2M} n^n\mathrm{ac}_p(q_{2M})
 \prod_a (-1)^{m_a}\operatorname{Res}(h_a,b_a).
\]
Indeed two scaled eigenvalues in a pair multiply to \(-b_\zeta\);
globally \(\mathrm{disc}P=(-1)^{n(n-1)/2}n^n\prod_\alpha G(\alpha)\).
The scaling from \(P\) to \(F\) is a square. When \(M>0\) the shallow sign
uses a nonconstant coefficient. The formula needs no shallow/wild
classification or leading-band squarefreeness. It excludes \(p\mid n\).

For \(p>n\), independently write \(\bar P=H^2 R\) where \(H=\prod h_a\);
\(R\) is squarefree and coprime to \(H\). Choose Frobenius to fix
\(\sqrt p\). A cycle of two-root blocks is even, and its return action
has the character of \(b_\zeta\) in the residue field of the orbit. The
complement has sign \(\chi_p(\mathrm{disc}R)\); the full unit character is
\(\chi_p(\mathrm{disc}R)\prod_a\chi_p(\operatorname{Res}(h_a,b_a))\).
Even residue degree and even depth kill corresponding parity bits, not
these unit bits. For odd-square \(n\), the curvature multiplier of \(u\)
is equivalent to \(2(1-\zeta)\) modulo squares (both \(n\) and \(\zeta\)
are squares). On an inversion-stable orbit of degree \(2f\), with \(q=p^f\),
one has \((1-\zeta)^{q-1}=-\zeta^{-1}\). Since \(2\) is a square in
\(\mathbf F_{q^2}\) and the odd order of \(\zeta\) divides \(q+1\), the
curvature character is exactly \((-1)^{(q+1)/2}\).
If the harmonic unit \(u\) is in \(\mathbf F_q^\times\) its character
is positive; if \(u^q/u=-\zeta^j\) the curvature sign cancels against it.
These are tests on actual angular components, not valuation projections.

## 4. Controls and open obligation

At actual hard \(n=25,p=31\), the two split depth-one disks cancel in
the valuation and in their combined unit sign; the complement is
negative. The normalized discriminant has nonsquare residue (3 up to a
square), so \(p=31\) still gives an odd Frobenius. #236 already recorded
the two ramified pairs and even inertia. At actual \(n=21,p=41\), a
quadratic orbit contributes raw depth 2 and curvature character \(-1\)
but combined label character \(+1\). The script compares both pencils
above the degree, and the linear pencil below the degree, against
exact integer resultants and independent unramified quotient lifts.
A synthetic constant shift at \(n=25,p=11\) additionally exercises
one extracted depth-two pair with nonintegral complementary roots.
The bounded rational multiplier below the degree is prose only.

Two synthetic perturbations change only the constant term of \(F_{25}\)
at \(p=751\), preserving \(F'\), \(\bar F\), the isolated split label and
exact depth two. Its normalized unit sign can be either sign.
Thus the local reduction, critical geometry and all depth data
cannot alone force this sign. These are not actual harmonic degrees.

Replay: python3 Yamamura/Research/check_labeled_derivative_faces.py.
The \(p\)-adic bridge is prose. Lean checks the distinct-label linear
formula, the invertible Hankel matrix and the inversion curvature algebra.
First formal gap: prove the scaled Gauss initial polynomial formula,
then the Newton-disk and isolated complementary vertex comparisons.
The mathematical gap is **pointwise**: force a candidate prime for each
residual third-quarter odd square whose recovered valuation or unit sign
is nontrivial. These results do not prove existence or add degree coverage.

## Lean verification status

`Yamamura.Research.LabeledDerivativeFaces` compiles under Lean 4.36 and is kernel-checked: specialized face first-coefficient extraction, center polynomial derivative at a label as the erase-product, and label recovery `b_i = −c·(deriv h)(z_i)²/D` — the labeled Newton-face recovery core, with moment invertibility. Registered as graph node `labeled-derivative-faces-input`. Local-field and Newton-face bridges remain unformalized.
