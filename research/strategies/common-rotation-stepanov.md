# Simultaneous rotations of the truncated logarithm

Scope: [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871), with a consequence also for [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870). This is a paper proof, not a Lean theorem. It uses the actual constant term 1, allows rotations only defined over the algebraic closure, and gives no odd-valuation existence assertion.

Let \(p>n>1\) with \(p\) prime, \(K=\overline{\mathbf F}_p\), and \(S=\{x\in\mu_n\setminus\{1\}:F_n(x)=0\}\). For distinct \(a_1,\ldots,a_k\in\mu_n\), put \(I=\bigcap_i a_iS\). For integers \(A,B,D>0\) and \(0\le C<p\), set
\[
M=\binom{C+k}k,\qquad H=M(A-1)+(k-1)\binom M2.
\]
If \(H+M-1<n,\ D<p,\ ABM>AD+k\binom D2\), then
\[
|I|\le \left\lfloor \frac{A-1+n(B-1+C)}D\right\rfloor.
\]
This refines the single-logarithm exponent of [#442](https://github.com/porarrirr/yamamura-conjecture/pull/442) on genuine common-rotation subsets, rather than improving the single-set bound. Compare [#436](https://github.com/porarrirr/yamamura-conjecture/pull/436) for rotations and [#167](https://github.com/porarrirr/yamamura-conjecture/pull/167) for individual relative Cauchy support.

## Low-jet injectivity

Write \(f_i=F_n(X/a_i)\), \(Q=\prod_i(X-a_i)\), \(Q_i=Q/(X-a_i)\). Direct differentiation gives \(f_i'=(X^n-1)/(X-a_i)\). Define \(E=Q\partial_X-\sum_i Q_i\partial_{Y_i}\).

Suppose a nonzero \(P\) of \(X\)-degree \(<A\) and total \(Y\)-degree \(\le C\) vanishes after substitution \(Y_i=f_i\) modulo \(X^n\). Then \((E^jP)(X,\mathbf f)\equiv0\bmod X^{n-j}\) for \(0\le j<M\): differentiate the preceding congruence and use
\[
Q(P(X,\mathbf f))'=(EP)(X,\mathbf f)+X^n\sum_iQ_i(\partial_{Y_i}P)(X,\mathbf f).
\]

Take coefficient rows on the \(M\) monomials in descending graded lexicographic order over \(K(X)\). The first \(r\le M\) independent iterates before the first dependence span an \(E\)-stable space \(V\), by the Leibniz rule. Row \(j\) has entry degree at most \(A-1+j(k-1)\), so every \(r\)-row minor has degree at most \(H\). In the original rows take the determinant \(\Delta\ne0\) of the pivot columns. Cramer's rule gives the last reduced-echelon row \(U\) entries with common denominator \(\Delta\) and numerator degrees at most \(H\).

The leading monomial of \(U\) is the smallest possible for a nonzero vector in \(V\); its coefficient is 1. Thus \(EU=0\): differentiating coefficients kills the leading coefficient, and differentiating in \(Y\) decreases total degree. Let \(h=\deg_{\mathbf Y}U\). All coefficients in the degree-\(h\) part \(U_h\) have derivative zero. The kernel of \(\partial_X\) in \(K(X)\) is \(K(X^p)\), and a nonconstant rational function there has reduced numerator or denominator degree \(\ge p>H\); hence these coefficients belong to \(K\). If \(h>0\),
\[
\partial_X U_{h-1}=\sum_i\frac{\partial_{Y_i}U_h}{X-a_i}.
\]
Since a rational derivative has zero simple-pole coefficient at every \(a_i\), distinctness forces all \(\partial_{Y_i}U_h=0\), impossible for \(0<h\le C<p\). Thus \(U=1\). Cramer's rule writes \(\Delta\) as a polynomial linear combination of the first \(r\) rows. Substitution shows \(X^{n-r+1}\mid\Delta\), contradicting \(\deg\Delta\le H<n-M+1\). This proves low-jet injectivity without assuming unrestricted algebraic independence in positive characteristic.

## Multiplicity estimate

Use polynomials \(\Psi(X,Z,\mathbf Y)\) of separate \(X,Z\)-degrees \(<A,<B\) and total \(Y\)-degree \(\le C\). Substitution \(Z=X^n,\mathbf Y=\mathbf f\) is injective on this space: divide by the lowest occurring power of \(Z\) and apply low-jet injectivity modulo \(X^n\). The derivation
\[
T=XQ\partial_X+nZQ\partial_Z+X(Z-1)\sum_iQ_i\partial_{Y_i}
\]
becomes \(XQ\,d/dX\) after substitution and raises \(X\)-degree by at most \(k\). The requirements \((T^j\Psi)(X,1,\mathbf0)=0\) for \(0\le j<D\) impose at most \(AD+k\binom D2\) homogeneous linear conditions on \(ABM\) coefficients. Choose a nonzero solution. At \(x\in I\), \(XQ\) is nonzero (\(x/a_i\ne1\) for each \(i\)). Triangularity gives vanishing of the first \(D\) ordinary derivatives, so the multiplicity is at least \(D\) by \(D<p\). The degree is at most \(A-1+n(B-1+C)\), proving the bound.

For fixed \(k\), write \(u=n^{1/(2k+1)}\). Choose \(C=B=\lfloor u\rfloor,\ A=\lfloor n/(2M)\rfloor,\ D=\lfloor u^{k+1}/(4k!)\rfloor\). Then \(H+M-1=n/2+o(n)\). Dividing the variable and constraint counts by \(u^{2k+2}\) gives limits \(1/2\) and \(1/8+k/(32(k!)^2)<1/2\), respectively. The degree-to-multiplicity ratio gives
\[
|I|\le (8k!+o(1))n^{(k+1)/(2k+1)}.
\]

## Simultaneous conductor support

Fix \(t\mid n\). For each \(d>1\) dividing \(n\), with \(t\mid d\), whose kernel of \((\mathbf Z/d)^\times\to(\mathbf Z/(d/t))^\times\) has size \(t\) and lies in \(\langle p\rangle\), let \(f_d=\operatorname{ord}_d(p)\) and let \(b_d\) count Frobenius orbits of primitive \(d\)-th roots in \(S\). Each orbit is stable under multiplication by \(\mu_t\): mapping an exponent \(u\) to \(u+j(d/t)\) stays in the same kernel coset, and the kernel-size hypothesis means all \(t\) such exponents are units. The union is thus in every \(a_iS\) with \(a_i\in\mu_t\). Distinct conductors have disjoint orbits. For any \(k\le t\), the same bound holds on \(\sum_d f_db_d\). In particular for a shared odd nontrivial kernel one can take \(k=3\), giving \(O(n^{4/7})\).

This counts contact roots, not their depth, angular value or total rational valuation. The trivial-kernel (including fully split) sector, \(p\le n\), and a uniform all-site sign contradiction remain open. First formalization goal: the bounded-degree low-jet injectivity lemma. The Lean proof of this estimate has not been written.
