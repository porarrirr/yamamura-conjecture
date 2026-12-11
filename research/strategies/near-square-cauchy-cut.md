# An unbounded saturated-long-row cut in harmonic leading bands

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1), [#102](https://github.com/porarrirr/yamamura-conjecture/pull/102), [#167](https://github.com/porarrirr/yamamura-conjecture/pull/167), [#554](https://github.com/porarrirr/yamamura-conjecture/pull/554), [#557](https://github.com/porarrirr/yamamura-conjecture/pull/557), [#598](https://github.com/porarrirr/yamamura-conjecture/pull/598). Mathematical research, target/exploration. Fixed endpoint, graph, toolchain and workflows unchanged.

## Exact statement

Let \(t\ge2,\ 1\le q<t,\ b=q(t+1)\), and let \(p>b\) be prime. In **any** field of characteristic \(p\), there is no \(y\) such that all the clipped Cauchy rows vanish:
\[
  \sum_{j=0}^{q-1}\frac{y^j}{i+tj}
     +[i\le q]\frac{y^q}{i+tq}=0 \qquad (1\le i\le t).
\]
The indicator-zero branch does not evaluate its denominator. This is unbounded in \(q,t,p\), not a bounded search like the one in #554. The extreme odd-\(t\) boundary \(b=t^2-1\) also has a short direct proof without polynomial certificates.

For the actual harmonic band \(H_b(X)=\sum_{i=1}^b X^i/i\), a root \(x\) with \(y=x^t\) and relative degree \(t\) over a base field containing \(y\) would force these rows by expanding in the basis \(x,\ldots,x^t\). Hence at such a leading digit, a nonsplit norm contribution with this relative length is **absent**, not merely even. For odd relative length \(t\ge3\), every surviving band must now obey the necessary lower bound
\[
                         2b\ \ge\ t^2+4t-1 .
\]
Neither conclusion asserts that a different nonsquare witness exists. In particular the fully split sector remains.

## 1. Rational shift, avoiding the rank-only obstruction

For the saturated long rows the extended rational function and its numerator are
\[
 R(X)=\sum_{j=0}^q\frac{y^j}{X+tj},\qquad
 Q(X)=\prod_{j=0}^q(X+tj)R(X).
\]
Since \(Q(0)=t^q q!\ne0\) and its first \(q\) distinct values vanish, \(Q=C P\), \(P(X)=\prod_{i=1}^q(X-i)\), \(C=(-1)^q t^q\). This uses only the long rows, whose denominators really lie within \(b\). In the rational function field (without evaluating extra poles at the short rows),
\[
 R(X)-yR(X+t)=1/X-y^{q+1}/(X+t(q+1)).
\]
Write \(K=t(q+1)\) and \(V=\prod_{i=1}^q(X+ti)\). Multiplication by \(X(X+K)V\) gives the polynomial identity
\[
       (X+K)Q(X)-yXQ(X+t)
          =[K+(1-y^{q+1})X]V(X).
\]
The leading coefficient says \(1-y^{q+1}=C(1-y)\). Writing \(\lambda=C^{-1}\) therefore gives the exact identity
\[
       (X+K)P(X)-yX P(X+t)
          =[K\lambda+(1-y)X] V(X).                 \tag{1}
\]
The recurrence is particular to the **geometric** coefficient vector. A linear Cauchy kernel need not satisfy it.

## 2. All saturated mixed lengths via four short symbolic minors

Let \(E_j\) be the \(j\)-th elementary symmetric polynomial of \(1,\ldots,q\), extended as a polynomial in \(q\) by Newton identities and the polynomial power sums. For \(k=1,\ldots,6\) let
\[
 S_k=\sum_{j=0}^k (-1)^j E_j \binom{q-j}{k-j}t^{k-j}.
\]
The coefficient of \(X^{q+1-k}\) in (1) yields the following affine row in \(y,\lambda,1\):
\[
 \bigl(t^k E_k-S_k,\ -K t^{k-1}E_{k-1},\
 (-1)^k E_k+K(-1)^{k-1}E_{k-1}-t^k E_k\bigr).       \tag{2}
\]
For \(q\ge10\) these degrees are all available; the denominators of the six \(E_j\) formulas have only small prime factors, all less than \(p>b\). No division by a moment determinant is done in the finite field.

For indices \(1,2,k\), \(k=3,4,5,6\), multiply the augmented determinant by \(192,5760,138240,5806080\) respectively and divide by
\[
       -q^2 t^2(q+1)^2(t+1)\prod_{i=1}^{k-2}(q-i).
\]
All factors divided out are units at \(p>b\) in this range. These four normalized determinants are integer polynomials \(M_3,M_4,M_5,M_6\). Any solution of (1) annihilates them all. The normalized family has these two polynomial consequences over the localization away from primes \(2,3,5,13\):
\[
 \begin{split}
 A&=t(t-1)(t+1)(10t^2+7t-2),\\
 B&=qt-q+120t^4-26t^3-121t^2+28t-1 .
 \end{split}
\]
Here the localization is verified, not inferred from a rational Gröbner basis alone. The exact checker reconstructs two integer-ideal certificates for **each** of \(A,B\), using 21 specified S-pair steps in each construction. It checks the resulting polynomial *equalities* by multiplication. The first construction uses \(M_3,M_4,M_5\), the second also \(M_6\). For \(A,B\) the respective gcds of the two cleared denominator multipliers are 323481600000 and 6307891200000; their least common multiple has prime support exactly \(2,3,5,13\). Consequently every \(p>b\) under consideration sees both identities, even if one of the two rational computations is individually unreducible at that prime.

The factors \(t,t-1,t+1\) in \(A\) are units here, so \(F=10t^2+7t-2=0\). The identity
\[
       B=(t-1)(q-10t+3)+(12t^2-11t-1)F
\]
now forces \(q\equiv10t-3\pmod p\). This contradicts \(q<t\), \(q\ge10\) and \(p>q(t+1)\), since \(0<10t-3-q<10t\le q(t+1)<p\).

For \(q\le9\), if \(t\ge2q\) there are at least \(q\) short rows. The short-row rational numerator has degree at most \(q-1\) but these \(q\) distinct zeros; its residue at the first pole is 1, contradiction. The remaining small parameter set \(q<t<2q\) has exactly 36 cases. In each, the gcd of resultants of the first row with all other cleared rows has no prime factor above \(b\), checked by integer gcd and division by the primes through \(b\). This is exhaustive in \(p\), not a prime sampling argument. Pairwise intersections are used only as a necessary condition.

**General necessary digit bound.** Write an arbitrary \(b=tq+r,\ 0\le r<t\). For \(q<t\), rank or the separate rational numerators exclude \(r\ge q+1\) (too many long rows) and \(t-r\ge q\) (too many short rows). This work also excludes \(r=q\). Thus \(t-q<r<q\), which for odd \(t\) implies \(q\ge(t+3)/2\). Then \(b=tq+r\ge(t-1)q+t+1\) proves the displayed bound. If \(q\ge t\), the only lower endpoint \(b=t^2\) is already excluded by \(t\) short rows, and \(t^2+1\ge(t^2+4t-1)/2\). If \(b<t\), basis independence excludes a root directly. This strengthens the earlier mixed-row lower bound \(2b\ge t^2+2t+1\); it is still a necessary support filter, not a witness.

## 3. Independent short proof when \(b=t^2-1\)

Here \(q=t-1\), and take \(t\) odd, \(t\ge3\). Since \(p>t^2-1\) and \(t^2\) is composite, the extra denominator \(t^2\) at \(i=t\) is a unit. The short row says
\[
 R(t)=y^{t-1}/t^2,\quad\text{but}\quad Q(t)/D(t)=C/t^{t+1}=1/t^2
\]
since \(C=t^{t-1}\), where \(D(X)=\prod_{j=0}^{t-1}(X+tj)\). Thus \(y^t=y\). In the polynomial shift identity before dividing by \(C\), the leading comparison becomes \(C(1-y)=1-y\).

Let \(e_1,e_2,e_3\) be the first three elementary symmetric coefficients of \(1,\ldots,t-1\). They satisfy \(2e_1=t(t-1)\), \(24e_2=t(t-1)(t-2)(3t-1)\), and \(48e_3=t^2(t-1)^2(t-2)(t-3)\). The next coefficients, using \(P(X+t)=\prod_{i=1}^{t-1}(X+i)\), are exactly the equations in the Lean lemma extreme_coefficient_cut. If \(y=1\), the first gives \(C=t\), and the second forces \(2t^3 e_1=0\), impossible. If \(y\ne1\), then \(C=1\); the first gives \((t-1)y=t+1\). After multiplying the third by \(t-1\), we get
\[
       (1-t^2)\big((t-1)t^2 e_2-2t e_3\big)=0.
\]
Multiplying the bracket by 24 gives \(2(t+1)(t-1)^2(t-2)t^3\), a unit at \(p>t^2-1\). This proves the extreme case uniformly without any claim that the mixed matrix itself has full rank.

## 4. Actual use and adversarial controls

* **Unbounded split-base application:** \(t=127,\ q=82,\ b=10496,\ p=11177,\ n=121059829^2\). Strict Q3 at \(2^{53}\), leading depth 3, and \(127^2\mid n\). The primitive conductor-16129 root has base degree 1 for its 127th power and relative degree 127 (not 1). The general theorem excludes this actual odd-length nonsplit harmonic support. An independent direct modular gcd of the first row with \(\Phi_{127}\) is 1. The dimension is outside #554's bounded computation; this does not mean the full discriminant was determined.
* **Genuine rank-only obstruction:** \(t=19,\ b=360,\ p=503\). The matrix rank is 18, and the normalized vector is exactly the Cauchy pole kernel, but its second and third coordinates already disprove a geometric progression. It occurs at strict-Q3 degree \(56146029386543386029565058676144325099^2\) at \(2^{250}\) with depth 27. The 19th-power base degree here is 9, so the prior split-base refinement also excludes it; this is a counterexample to using rank alone, not a new exclusion inside that previously treated sector. The new application above has base degree 1.
* The repo's unrestricted row-coprimality counterexamples are not contradicted: the assumption \(b=q(t+1)\) matters. For \(t=3,b=10,p=11\), \(H_{10}\) vanishes on the cube roots of 1 in \(\overline{\mathbb F}_{11}\), with primitive cube roots in relative degree 2 over the prime field rather than 3. This serves only as a row-equation control; \(10\) is not a saturated digit for \(t=3\).

Python reconstructs exact tracked rational identities and checks both multiplication identities after every target reduction, the two multiplier gcds, the 36 small gcd rows and the two anchors. Lean checks the telescoping shift, determinant implication, final localization arithmetic and inequality, a direct field proof of the extreme coefficient contradiction, and the finite controls. The symbolic S-pair certificates and the transfer to actual norm factors are separate exact arithmetic and written arguments. Python 3.12.16/SymPy 1.14 exact replay about 4.1 s and 56,896 KiB. Lean/Mathlib 4.36 ordinary verifier: 4,206 jobs, all three kernel replays, eight tests and audit; core 7 direct/2,651 transitive imports, anchor 4/3,291. Replay `python3 Yamamura/Research/check_near_square_cauchy_cut.py`; `python3 -m unittest discover -s tests`; `python3 scripts/verify.py`.

**First residual obligation:** the unclipped gap between the two row blocks when \(t-q<r<q\) remains, as does leading digit \(b\ge t^2+1\). Fully split prime witnesses and cancellation across surviving conductors are still not controlled. This is not an endpoint.

## Lean verification status

`Yamamura.Research.NearSquareCauchyCut` and `.NearSquareCauchyCutAnchor` compile under Lean 4.36 and are kernel-checked: row shifting, affine minor algebra, the extreme coefficient cut, the localization implication `q ≡ 10t−3 mod p` and its impossibility for q≥10, mixed digit bounds, and both anchors including the nongeometric kernel control. Registered as graph nodes `near-square-cauchy-cut-input` and `near-square-cauchy-cut-anchor-input`. The tracked S-pair identities and norm transfer remain unformalized.
