# A single cofactor resultant certifies full square towers

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7564465166)),
#40/#131/#134/#149/#315/#329/#396/#479. Mathematical research,
exploration. Credit #134 for shallow cofactor transfer and its
singular second-band applications, #149 and #329 for the \(m=9\)
tower cases, and #315 for the nonzero unit test with \(p>m\).
The delta is an **aggregate full-resultant criterion** with no
band restriction, including \(p\le m\) and singular norms, and its
use on actual composite Q3 towers. This is not a universal selector.

## Exact full squareclass transfer

Let \(p\) be odd, \(m>1\) odd and prime to \(p\), \(a\ge2\),
\(n=m p^a\), \(h=\lfloor\log_p m\rfloor\), and
\[
 B_m(X)=p^h\sum_{j=1}^m X^j/j,\qquad
 C_m=\operatorname{Res}(\Psi_m,B_m),\qquad
 A_n(X)=p^{h+a}F_n(X).
\]
The coefficients of \(B_m,A_n\) are \(p\)-integral. Assume
\[
    v_p(H_m(1))<2,\qquad v_p(C_m)\le h+1 ,
    \quad H_m(1)=\sum_{j=1}^m1/j .
\]
Then the **entire** local discriminant squareclass is
\[
 [\operatorname{disc}(F_n)]_p
   = [(-1)^{n(n-1)/2} n C_m]_p .
\]
In particular, for \(m\) an odd square and \(a\) even it is just
\([C_m]_p\). The second hypothesis can instead be softened to the
pointwise condition that each nonidentity \(m\)-th root has
\(v_p(B_m(\eta))\le h+1\). The resultant bound implies this,
since in an unramified splitting field the resultant is a
product of those nonnegative valuation factors. This avoids
having to inspect a high-degree wild conductor at all.

To prove the result, decompose every \(n\)-th root as \(\eta\xi\)
with \(\eta^m=1\), \(\xi^{p^a}=1\). For \(\eta\ne1\), the terms
with denominator indices divisible by \(p^a\) give precisely
\(B_m(\eta^{p^a})\). The constant and the terms of denominator
valuation at most \(a-2\) are divisible by \(p^{h+2}\). In the
remaining layer, the actual expression is \(p^{h+1}\) times
\[
  \sum_{b=1}^{p-1} \sum_{j=0}^{m-1}
     \frac{(\eta\xi)^{p^{a-1}(b+pj)}}{b+pj}.
\]
Since \(\xi^{p^a}=1\), the inner geometric factors reduce to
\(\sum_{j=0}^{m-1}\bar\eta^{p^a j}=0\), using reduction of
the denominators to \(b\ne0\). This proves strict comparison
\(v_p(A_n(\eta\xi)-B_m(\eta^{p^a}))>h+1\).

For \(\eta=1\) the same comparison to \(B_m(1)\) holds: the
remaining layer has zero reduction after division by \(p^{h+1}\),
because \(\bar\xi=1\) and
\(m\sum_{b=1}^{p-1} b^{-1}=0\) in \(\mathbb F_p\). The first
hypothesis gives \(v_p(B_m(1))\le h+1\). All ratios of actual
critical values to their tame comparators are therefore 1
modulo the maximal ideal in the splitting extension.
The product of these ratios is rational over \(\mathbb Q_p\),
and so a square, by Hensel for odd \(p\). Since
\(\eta\mapsto\eta^{p^a}\) permutes all nonidentity tame roots,
the comparator product is precisely
\(C_m^{p^a}B_m(1)^{p^a-1}\), accounting for the omitted
identity root. Its squareclass is \(C_m\). Finally the exact
discriminant prefactor \((-1)^{n(n-1)/2}n p^{-(h+a)(n-1)}\)
gives the displayed result. No claim of depth transfer outside
the stated range.

In the square-degree setting, one can test the same criterion
using the integer norm of \(L_m H_m(X)\) instead of \(C_m\):
the \(p\)-unit normalization factor \(L_m/p^h\) has exponent
\(m-1\), even, so it changes neither valuation nor squareclass.
For the primes of the closed trees in #479 the identity condition
is automatic for every coprime odd-square cofactor \(m\).

## Actual composite Q3 checks and single surviving coordinate

Take \(m=225\), \(p=31\) or \(61\). Both have \(h=1\),
\(v_p(H_m(1))=-1\), and \(v_p(C_m)=1\). The primitive
nonidentity tame gcd is linear, with root 7 at 31 and
42 at 61. Both have **order 15** in the respective
multiplicative residue field. Thus \(F_{225\,31^{2k}}\) and
\(F_{225\,61^{2k}}\) have nonsquare discriminant at their
indicated ramified prime for every \(k\ge1\). The first
degrees 216225 and 837225 already lie in Q3, and each tower
meets the strict Q3 interval infinitely often by irrationality
of \(\log_2 p\). No claim of priority over other individual
witnesses. These cofactors have leading bands 7 and 3, not
the singular second band. At every even layer in each
tower the **only odd rational conductor valuation at this
prime is that of \(R_{15}\)**: the single tame depth-one
root contributes there; all wild lifts have the same depth
but even multiplicity, the other tame coordinates are units,
and the pure ramified correction is zero. This is an actual
noncancellation witness, not only nonsquareness of a block.

The replay includes also \(m=49,p=23\) (unit case below
degree \(m\)), \(m=289,p=7\) (unit case with \(h=2\)),
\(m=25,p=11\) (#134 singular second-band control) and
\(m=9,p=37\) (#149/#329 control). It evaluates exact cofactor
resultants by integer arithmetic, then folds the **original**
full-tower coefficients into the two independent tame and wild
variables at \(a=2,4\), using each term of relevant depth
rather than the claimed block identity. The replay verifies
congruence modulo \(p^{h+2}\) for all nonidentity tame
factors and the strict \(h+1\) bound for the identity by its
reduced wild polynomial. It does not attempt an enormous
integer discriminant computation.

Run `python3 Yamamura/Research/check_shallow_cofactor_resultant.py`
(python-flint 0.9.0, SymPy 1.14.0) and `python3 scripts/verify.py`.
Lean checks the geometric cancellation and reciprocal algebra.
It also proves that a finite product of principal units in
the concrete \(\mathbb Z_p\) is principal, that such a unit is
a square for odd \(p\) by Mathlib's Hensel lemma, and the
squareclass transfer identity with odd/even comparator
multiplicities. It does not yet formalize the splitting-field
valuation comparison or its identification with the actual
resultant.

For a general Q3 degree, it remains to **force a candidate
prime with the successful actual cofactor squareclass**, or
use another witness for the degrees without such a divisor.
This criterion does not address the prime-square case \(m=1\)
or certify all composite degrees.

## Lean verification status

`Yamamura.Research.ShallowCofactorResultant` compiles under Lean 4.36 and is kernel-checked: tame geometric block vanishing, inverse same-residue algebra, and the Hensel squareclass transfer — every principal p-adic unit `‖u−1‖ < 1` at odd p is a square in `ℤ_[p]` via `hensels_lemma`, with principal-unit product closure. Registered as graph node `shallow-cofactor-resultant-input`. Field and resultant proofs remain unformalized.
