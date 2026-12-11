# Elementary 2-adic escape for actual reciprocal critical pairs

## Pointwise conclusion

Let $g\ge2$ be even, $n>1$ odd and $p=n+g$ prime. For a nonidentity
$n$th root $x$ over $\overline{\mathbb F}_p$, call
$F_n(x)=F_n(x^{-1})=0$ a reciprocal collision. There is an effective
nonzero integer $B_g$ divisible by every prime \(p\) allowing such a
collision, with
\[
 \log|B_g|=O(g^4)\qquad\text{for all even }g.
\]
For power-of-two gaps the stronger bound is \(O(g^3)\).
Thus the respective sufficient exclusion windows are a small
constant times \((\log p)^{1/4}\) and \((\log p)^{1/3}\)
(the latter restricted to dyadic gaps).
This strengthens the \(O(g^5)\) height-based bound in #616 and
requires no theorem about heights of algebraic numbers.
It addresses reciprocal pairs, not all cross-orbit collisions as
considered in #615/#617, and is not a nonsquare-unit criterion.

## Actual finite-log reduction

Put \(L=\operatorname{lcm}(1,\ldots,g-1)\) and
\[
 P=P_g=L\left(1+X^g+
      \sum_{i=1}^{g-1}\frac{g}{i(g-i)}X^i\right).
\]
This is the cleared polynomial in #616: at \(x^n=1\),
pairing complementary denominators in the complete finite log gives
\(P(x)/L=F_n(x)+x^gF_n(x^{-1})\) modulo \(p\). The only denominators
in this pairing and clearing are prime to \(p>g\).
Since \(x^p=x^g\), an actual reciprocal collision forces
\[
             P(x)=P(x^g)=P(x^{g^2})=0 .
\]
We will rule out these three equalities in characteristic zero,
by using \(v=v_2\) on an algebraic closure of \(\mathbb Q_2\).

The small gaps can be dispatched by exact trace reduction. For
\(g=2\), the only zero of \(P=(X+1)^2\) maps to 1. For \(g=4\),
the trace of the primitive reciprocal polynomial is proportional to
\(A(t)=3t^2+4t-3\), with \(t=X+X^{-1}\). Modulo 5 its monic
version is \(t^2+3t+4\) and the remainder after fourth-power
trace composition is \(3t+3\), whose root \(-1\) is not a zero
of the first polynomial. Thus there is no characteristic-zero
one-step return for \(g=4\).

## Nonunits and dyadic gaps

Write \(T=2^h\) for the largest power of 2 strictly below \(g\);
then \(v(L)=h\). The coefficients of \(P\) are integral,
reciprocal and have endpoints of valuation \(h\).
For a root \(x\) with \(v(x)\ne0\), one has
\[
                     1/g\le |v(x)|\le h.
\]
For the lower bound, assume \(v(x)>0\) using reciprocity. Divide
\(P\) by the largest common power of 2 in its coefficients.
If \(v(x)<1/g\), the term with the **least** index of valuation-zero
coefficient is uniquely minimal: its valuation is less than 1,
the later valuation-zero terms have larger valuation, and all
other coefficients have valuation at least 1. This contradicts
vanishing. For the upper bound a depth \(v(x)>h\) makes the
constant term of \(P\) uniquely minimal. Now two \(g\)th-power
steps give \(|v(x^{g^2})|\ge g>h\).

If \(g=2^k\) with \(k\ge3\), \(T=g/2\) and the valuation of
the coefficient at \(0<i<g\) is
\[
              h+k-2v_2(i).
\]
Its minimum 1 is unique at \(i=T\), and the endpoints have
valuation \(h\ge2\). In particular there are no unit roots.
In the positive-depth argument above, \(1/g\) improves to
\(1/T\), since the unit coefficient after division by 2 is
exactly at \(T\). On the other side, a depth at least 1 makes
the constant term uniquely minimal because
\(i\ge 2^{v_2(i)}\ge 2v_2(i)\); the valuation difference from
the constant is then positive at every interior index and the
top term as well. Thus \(1/T\le|v(x)|<1\).
Already one \(g\)th power has depth at least 2 in absolute
value, so cannot return to a zero of \(P\). This is stronger
than the general two-step conclusion.

## Unit disks and escape

Now \(T<g<2T\); put \(D=2T-g\) and \(\nu=v_2(g)=v_2(D)\).
Modulo 2 the cleared polynomial is
\(X^{g-T}(1+X^D)\), since the only denominator of 2-adic
valuation \(h\) is \(T\).
The reduction of any unit root has odd order \(d\mid D\).
Take its canonical odd-order lift \(\zeta\) and write
\(x=\zeta(1+y)\) with \(\delta=v(y)>0\).
The centers for \(x^g\) and \(x^{g^2}\) are \(\zeta^g\) and
\(\zeta^{g^2}\). Crucially \(g\equiv2T=2^{h+1}\pmod d\),
so moving centers is arithmetic Frobenius to the \((h+1)\)st
power on the finite unramified extension containing these
odd roots of unity. It preserves all valuations in the
corresponding translated polynomials and carries each disk,
including its deep roots, to its successor. See the
[unramified lift and Frobenius description](https://public.websites.umich.edu/~mmustata/zeta_book.pdf#page=121).

We recall the odd-torsion exclusion from #616. If \(P(\zeta)=0\),
the reduction gives \(\zeta^D=1\) exactly (odd roots retain their
order under reduction). Divide by \(2(L/T)\). Apart from
\(\zeta^T\), only the terms with denominators \(T/2\) and
\(3T/2\) can contribute modulo 2, and if both are present they
cancel. If only \(T/2\) is present the reduction forces
\(1+u+u^2=0\), \(u=\overline{\zeta}^{\,T/2}\), hence \(d=3\).
In that case \(g\not\equiv0\bmod3\) and the exact coefficient
of \(\zeta^{2g}\) in \(P(\zeta)/L\) is
\(-1+\sum_{j<g}w_j/j\) with \(w_j=2\) when
\(j\equiv2g\bmod3\) and \(-1\) otherwise.
For \(g\equiv1\), complete consecutive triples are negative
by strict convexity. For \(g\equiv2\), they are positive,
the first exceeds 1, and the last partial triple is positive.
Neither coefficient vanishes. Thus \(\delta\) is finite at
each considered root, and \(c=v(P(\zeta))\) is a positive
integer over the unramified center field.

Let \(P(\zeta(1+Y))=\sum A_jY^j\) and \(r=2^\nu\).
The first unit coefficient of this polynomial is at \(j=r\):
modulo 2 this follows from the multiplicity \(r\) at 1 of
\((1+Y)^D-1\), since \(D/r\) is odd. If \(c=1\), the constant
and this coefficient show by unique-minimum comparison that
every root in the disk has \(\delta=1/r\). Indeed for
\(0<\delta<1/r\) the \(r\)th term uniquely dominates, and
for \(\delta>1/r\) the constant does. If \(c>1\), the same
comparison at equality gives \(\delta>1/r\). Powered roots
in a \(c=1\) disk cannot return, since their depth strictly
increases and \(c\) is unchanged on moving centers.

### Uniqueness deeper than 1

For \(j\ge1\), binomial differentiation gives the exact formula
\[
 A_j=\frac{g}{j}\left[
 L\binom{g-1}{j-1}\zeta^g+
 \sum_{i=j}^{g-1}\frac{L}{g-i}\binom{i-1}{j-1}\zeta^i\right].
\]
It follows that \(v(A_j)\ge \nu-v_2(j)\).
For \(j=1\) the \(i=g-T\) term is the only unit within brackets,
so \(v(A_1)=\nu\). In \(P(\zeta(1+2Z))\) all nonconstant
coefficients are divisible by \(2^{\nu+1}\), the linear
coefficient has exactly that valuation, and the terms of
degree at least 3 are divisible by \(2^{\nu+2}\).
If \(c\le\nu+1\), there is no root with \(v(Z)>0\), since
the constant then uniquely dominates. If \(c>\nu+1\),
divide by \(2^{\nu+1}\); the linear coefficient is a unit
and Hensel's lemma gives exactly one root with \(v(Z)>0\). Uniqueness also follows because the
difference at any two such arguments is their difference
times a unit. Thus in each disk there is at most one root
of depth \(\delta>1\). When it exists its depth is
\(c-\nu\), by the same unique-minimum comparison between
the constant and linear terms at \(\delta>1\).

For \(c>1\) a root starts at \(\delta>1/2^\nu\).
An odd power preserves positive depth, and on squaring
the new depth is \(2\delta\) if \(\delta<1\), \(\delta+1\)
if \(\delta>1\), and at least 2 at equality. Thus after
the first \(g\)th power the depth is \(>1\). If the first
or second image is the center itself, it is not a root.
Otherwise a second powered root would have strictly greater
depth than the first while lying in the successor disk.
Frobenius identifies the singleton deep-root depth in
both disks. This is a contradiction. Hence no
characteristic-zero root can survive the two-step test.

## Effective prime bounds

Of \(P(X^g)\) and \(P(X^{g^2})\), at least one is nonzero at
each root of \(P\). Hence some \(t\in[1,g+1]\) gives a nonzero
integer resultant \(B_g=\operatorname{Res}(P,
P(X^g)+t P(X^{g^2}))\), since each root rules out at most one
\(t\). Every modular reciprocal collision prime divides this
integer by the actual Frobenius reduction above.
The opposite-degree bound on the resultant by coefficient norms
has exponents at most \(g^3\) and \(g\). Both logarithmic
coefficient norms are \(O(g)\), since
\(\log L=O(g)\) by the elementary Chebyshev bound and the
coefficient sum is \(L(2+2H_{g-1})\).
This gives the claimed \(O(g^4)\).
For dyadic gaps use \(\operatorname{Res}(P,P(X^g))\) instead,
where the degrees are \(g\) and \(g^2\), giving \(O(g^3)\).

## Verification and limit

~~~
python3 Yamamura/Research/check_reciprocal_newton_escape.py
python3 -m unittest discover -s tests
python3 scripts/verify.py
~~~

The Lean module checks the weighted binomial identity, bounds
on higher Taylor indices, the depth iteration and the rejection
of distinct depths after entry into the singleton disk.
The full local-field argument, resultant bridge and height-free
bound are written proofs; the ordinary verifier is not a proof
of the fixed Galois target. The independent exact replay also
checks Taylor coefficients, the dyadic polygon inequalities and
modular half-degree trace obstructions. At \(g=46\), the primitive
third-root center really has \(c=3>\nu+1=2\), so the deep disk
cannot simply be ignored; the deep-root valuation there is 2.
This is a characteristic-zero center, not an actual modular
collision example.

First residual goal: convert restrictions on both reciprocal
and cross-orbit collisions into existence of an odd total valuation
or a negative unit character for each prescribed degree.

### Observed exact replay

Python 3.12.16 / FLINT 0.9.0: 5,646 Taylor-coefficient checks,
1,200 depth-iteration controls, and 262,151 ordinate points in
exact dyadic Newton polygons through (g=2^{17}). The
primitive-third-root ledger through gap 8,192 has 1,359
eligible centers, 682 with (cge2), including 170 genuinely
deep centers (c>
u+1). All 512 even gaps through 1,024 have
an exact modular trace nonvanishing certificate, with 511
already passing the checked first-step test, plus one two-step
test, including all ten dyadic cases at one step. The one
two-step test is not evidence that the first resultant vanishes
over the rationals. Total 17.32 s, 39,776 KiB peak.

Lean/Mathlib 4.36 ordinary verifier passed: 4,196 jobs,
both kernel replays, import/axiom audit and eight tests.
Research module: 6 direct and 2,638 transitive imports.

## Lean verification status

`Yamamura.Research.ReciprocalNewtonEscape` compiles under Lean 4.36 and is kernel-checked: the weighted binomial identity, second-degree weight estimates, deep-depth uniqueness and the same-deep-coordinate contradiction behind the elementary 2-adic escape sharpening of the reciprocal collision bound. Registered as graph node `reciprocal-newton-escape-input`. The local-field argument and discriminant link remain unformalized.
