# Positive harmonic moment minors and joint depth recovery

For [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1),
[scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7657044925).
Mathematical exploration. The fixed target, result and graph are unchanged.
#831 uses the scalar reciprocal Gram trace for a full cover; here higher
minors certify bounds on the number of uncovered sites, including when
the scalar trace vanishes. #826 uses Smith strata and #832 uses norm
pencils; the present recovery uses one scalar determinant chain on a
single binomial fibre, and four depth marginals give the joint count.

## Exact depth hull on an actual fibre

Let \(x\) be a root of unity, and let the kernel size \(M\) divide
the degree \(n\), with \(x^{n/M}=1\). Work at an odd tame place
\(p\nmid n\); extending unramifiedly to split the fibre \(y^M=x\)
does not change the normalized valuation. In fact the local argument
only needs \(M\) invertible and that distinct fibre roots differ
by units. Use \(A=L F_n\) with \(L=\operatorname{lcm}(1,\ldots,n)\),
or \(A=p^{\lfloor\log_p n\rfloor}F_n\), which differs at \(p\) by a
unit. One can also take any nonzero local weight \(W(y)\), including
\(A(y)^P A(y^{-1})^Q\) or \(A(y)^P A(x^{-1})^Q\). Nonvanishing
for the actual weights follows already from \(A\bmod2\) being a
monomial on the torsion roots.

For a Laurent polynomial \(W\), put
\[
 C_r=\frac{1}{M}\sum_{y^M=x} W(y)y^{-r}.
\]
It is computed by reducing \(W\) in \(X^M=x\). If its reduced
coefficients are \(w_j\), then \(C_r=x^{-k}w_j\) for
\(r=kM+j,\ 0\le j<M\). No individual torsion roots need to be
computed. Define a Hankel or reciprocal Toeplitz determinant chain:
\[
 H_m=\det(C_{r+i+j})_{0\le i,j<m},\qquad
 T_m=\det(C_{j-i})_{0\le i,j<m},\qquad H_0=T_0=1.
\]
The fixed shift \(r\) may be chosen freely for depth recovery.
Sort the actual depths \(d_1\le\cdots\le d_M\), and put
\(S_m=\sum_{i\le m}d_i\). Cauchy--Binet expands either determinant
over size-\(m\) subsets of the roots. In the Hankel case the
matrix factors through the Vandermonde on \(y^{-1}\), with
diagonal \(W(y)y^{-r}/M\). In the Toeplitz case the two
Vandermondes are on \(y\) and \(y^{-1}\). Each summand has
valuation exactly the sum of its selected depths: all
Vandermonde factors are units. Therefore
\(v(H_m),v(T_m)\ge S_m\); equality holds whenever
\(d_m<d_{m+1}\) because exactly one subset attains the minimum,
and also at \(m=0,M\).

The lower convex envelope of either determinant chain is thus
exactly the polygon of \(S_m\), with slopes the full depth
multiset. Indeed \(S_m\) is convex and lies below all data;
any convex minorant is bounded by the chords through the
touched vertices, on which \(S_m\) is linear. Zero minors
are interpreted as points at infinity. Finite precision works
if the final depth sum is strictly below the precision: a zero
reading can be replaced by that precision, which is above the
true polygon since the weights are integral. This does not
claim that every individual minor has valuation \(S_m\).

A more general useful cut: for any \(m\) distinct exponents,
a Gram minor on those exponents has valuation at least \(m-h\)
if at most \(h<m\) of the fibre weights are units. This follows
by Cauchy--Binet, even though nonconsecutive Vandermondes might
no longer be units. Modulo \(p\) the complete matrix has rank
exactly \(h\); some leading minors before \(h\) can cancel.
The leading \(h\)-minor is nonzero by the same unique-subset
argument.

## Count the *joint* gap-two and odd/odd cases

Let two populations be paired sitewise, with depths \(a,b\)
(for example upper \(A(y)\) and reflected lower \(A(x^{-1})\),
or upper \(A(y)\) and its reciprocal \(A(y^{-1})\)).
Obtain four unordered spectra of \(a\), \(b\), \(a+b\), and
\(a+3b\) using the above determinant chains, not a chosen
pairing of roots. Put \(s_r=\#\{a+b\equiv r\bmod4\}\),
\(d_2=\#\{a+3b\equiv2\bmod4\}\), and
\(e_a=\sum(-1)^a,\ e_b=\sum(-1)^b\). The exact joint count is
\[
 \#\{a,b\text{ odd},\ a-b\equiv2\bmod4\}
   =\frac{4d_2-e_a-e_b+2(s_0-s_2)}8 .
\]
The ordinary shared-odd count is
\((\#a\text{ odd}+\#b\text{ odd}-\#(a+b)\text{ odd})/2\);
the gap-two count alone is \(d_2\).
The joint formula holds termwise: check the sixteen residue
pairs modulo four, or expand the indicator of \(a-b=2\)
with the fourth roots of unity and multiply by the oddness
indicator. The symmetric/inverse case has \(e_a=e_b\) and
requires only three unordered spectra. If \(b\) is a constant
parent depth on that fibre, factor it out before constructing
the minors and translate slopes by \(Qb\); the common unit is
irrelevant. This counts matched local conditions, not the
quadratic character of the rational product.

## Actual global support cuts for near covers

Take \(n=s^2\), \(M=s\), and all nonidentity lower roots \(x^s=1\).
For \(1\le k\le s-1\) the ordinary harmonic moment is
\[
 C_k(x)/L=\sum_{j=0}^{s-1}\frac{x^j}{k+s j}
   =\int_0^1 t^{k-1}\frac{1-t^{s^2}}{1-x t^s}\,dt .
\]
The real part of the weight in this integral is strictly
positive for \(|x|=1\) and \(0<t<1\). Thus for the Hankel
minor with shift \(r\ge1,\ r+2m-2\le s-1\), the quadratic
expression of any nonzero complex vector is the integral of
that weight times the squared absolute value of a nonzero
polynomial. Its real part is positive. Every such minor is
nonzero over the complex numbers at each lower root, and its
norm in the product lower algebra is a nonzero integer. If
an integral fibre has at most \(m-1\) ordinary units, every
such minor vanishes modulo the corresponding place.

For the reciprocal weights \(W(y)=A(y)A(y^{-1})\), the complex
value is positive at every \(y\), since the roots lie on the
unit circle. The moment matrix on any set of distinct exponents
modulo \(s\) is a positive definite Gram matrix of distinct
Fourier characters on the fibre. Each principal minor gives
a nonzero norm. At \(p\nmid s\) a fibre with at most \(m-1\)
uncovered inverse pairs (both upper endpoints nonzero) forces
all size-\(m\) minors to vanish. The leading Gram trace is only
the \(m=1\) test. For a matrix written with integral Laurent
coefficients,
\[
 T_j(x)=\sum_{k\equiv j\ (s)} b_k x^{(k-j)/s},\qquad
 b_k=\sum_i A_i A_{i+|k|}.
\]
Here \(T_j(x)\) names a scalar moment, not a chain determinant.
It is reduced modulo \(X^s-1\), then its Gram determinants
are normed via \(\operatorname{Res}(1+X+\cdots+X^{s-1},\cdot)\).
A common prime under the same lower place must divide each
rational norm, so using gcd of norms is sufficient for
exclusion even though it forgets the place labels. None of
these tests assumes the lower contact is in a particular
conductor or that the upper fibre splits over the lower
residue field. Any prime dividing a norm of a minor is only
a candidate for the required rank deficiency.

### Degree-wide exact checks

Use shifts 1 and 2 for the Hankel minors; use exponent sets
\(\{0,\ldots,m-1\}\) and \(\{0,\ldots,m-2,m\}\) for Gram minors.
At \(s=5,m=2\) and \(s=7,21,29,m=2,3\), the exact Gram norm
gcd is **1**, and the Hankel norm gcd has no prime divisor
above \(n\). Thus at \(n=49,441,841\), **every** tame prime
and nonidentity lower fibre leaves at least **three** inverse
pairs with both upper values nonzero; in particular that many
sites cannot cancel a pulled-back lower odd folded flag.
For ordinary values the analogous three-site conclusion holds
at every \(p>n\). At \(n=25\) these conclusions hold with two
sites. These are unfactored integer gcd certificates, not a
prime search or an all-degree theorem. The remaining sites
can still have even total rational contribution.

Exact local controls use direct Teichmüller evaluations and
independent coefficient reductions and both determinant shapes.
At \(25,p=31\), a size-five identity fibre has depths
\((0,0,0,1,1)\). At \(13225,p=11\) one size-five fibre has
depths \((0,0,0,1,2)\), and the inverse-channel comparison gives
two oriented gap-two sites and no common odd ones. At
\(3579^2,p=19\), the order-nine fibre over \(x=11\) with kernel
size three contains the contact 17. The reflected parent
\(x^{-1}=7\) has depth one. The four recovered spectra are
\((0,0,1),(1,1,1),(1,1,2),(3,3,4)\): one shared-odd site,
no gap-two site, hence no joint site. At this degree actual
interior minors are raised by cancellation, and the convex
envelope, not the raw list of minor depths, recovers the
correct spectrum.

Replay on Python 3.12.16 and SymPy 1.14.0:

    python3 Yamamura/Research/check_harmonic_moment_minors.py
    python3 scripts/verify.py

Lean proves strictness of the cost comparison, the chord
inequality, and the joint residue identity in full generality.
The determinant expansions, positivity, cyclotomic norms
and lifting interpretations are written proofs. The first
missing global step is to turn actual joint depth restrictions
or these uncovered sites into **one odd valuation of the full
rational product** at every prescribed strict-Q3 odd square.
The sparse fully split cases are not covered by a near-cover
bound; likewise recovering the joint count is not a proof
that all rational witnesses cannot cancel.
