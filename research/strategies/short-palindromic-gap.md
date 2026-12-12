# Short reciprocal traces above the degree

[Scope #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7654831948).
A gap of size \(\delta=p-n\) above the degree gives an
exact degree-\(\delta\) reciprocal-contact filter,
independent of the degree \(n\). It rules out an
unconditionally growing gap of even-Frobenius
upper contact at prime squares, and isolates the
inverse angular value through a small polynomial.
Compare [#677](https://github.com/porarrirr/yamamura-conjecture/pull/677)
for the degree-two projection and the different
\(p=2n-1\) half-row angular calculation.
The proposition here is about the arbitrary-\(f\)
mod-\(p\) short trace; it does not evaluate the
full divided value modulo \(p^2\).

## Exact short identity and angular value

Let \(p>n\) be odd prime, put
\(\delta=p-n\), \(d=\delta-1\), and let \(x^n=1\)
in an extension of \(\mathbb F_p\). For
\(F_s(X)=1+\sum_{j=1}^s X^j/j\),
\[
 F_n(x)+x^\delta F_n(x^{-1})
       =F_d(x)+x^\delta F_d(x^{-1})=:P_\delta(x).
 \tag{1}
\]
The formula holds even off the contact set.
Indeed reflection \(j\mapsto p-j\) gives
\[
 \sum_{j=1}^m x^{p-j}/j=-\sum_{k=p-m}^{p-1}x^k/k
 \qquad(m<p).
\]
Therefore the sum of the low part and the reflected part
is \(S_m(x)+S_{p-1-m}(x)-S_{p-1}(x)\), where \(S\)
omits the constant. This is symmetric in \(m,p-1-m\).
Finally \(x^p=x^\delta\). The full finite-interval
identity and the evaluated reciprocal-contact
equivalence are proved in Lean.

In particular, *given* \(F_n(x)=0\), the inverse is a
contact iff \(P_\delta(x)=0\). Without that premise this
is a necessary screen, not a converse. The polynomial is
monic reciprocal:
\[
 P_\delta(X)=1+X^\delta+
  \sum_{i=1}^{\delta-1}
       \left(\frac1i+\frac1{\delta-i}\right)X^i .
\]
When \(\delta\) is even, \(X^{-\delta/2}P_\delta(X)\)
is an explicit polynomial of degree \(\delta/2\) in
\(X+X^{-1}\). This gives either a degree-\(\delta\)
cyclotomic gcd or an equivalent real-half calculation.
It can be evaluated at an actual contact to compute
the reciprocal angular value: \(F_n(x^{-1})=
x^{-\delta}P_\delta(x)\). Since \(x\) has odd order
for the odd square problem, the power of \(x\) does
not affect the quadratic character; the same statement
for \(A=L_nF_n\) retains the known \(L_n\bmod p\) factor.
For example \(P_2=(1+X)^2\) gives a square reciprocal
unit for the unscaled polynomial when it is nonzero.
This computes the local component for inverse/mixed
Hilbert comparisons; it does not turn the inverse
word into a new global equation.

There is also a short derivative identity:
\(XP_\delta'=\delta X^\delta F_d(X^{-1})\).
At a non-split \(n\)-th root, a multiple zero of
\(P_\delta\) has order exactly two: multiplicity at
least two forces \(F_d(x^{-1})=0\), and its second
derivative at \(x\) is then a nonzero scalar times
\(F_d'(x^{-1})\). The latter cannot vanish because
\(d=p-n-1\) and \(x^{d}=1\) would imply \(x^{p-1}=1\).
This distinguishes a false repeated short zero from
a higher contact of the original function.

## Uniform above-degree gap

Suppose an order \(m\mid n\) contact occurs at \(p>n\)
with even residue degree \(f=\operatorname{ord}_m(p)\),
and \(-1\) belongs to its Frobenius orbit, i.e.
\(p^{f/2}\equiv-1\bmod m\).
This last condition is automatic for prime-power \(m\).
Then its entire orbit is reciprocal and \(f\le\delta\).
Since \(p\equiv\delta\bmod m\), we obtain
\[
                      m\le\delta^{f/2}+1
                           \le\delta^{\delta/2}+1.
 \tag{2}
\]
At \(n=q^2\) in the upper packet, for any fixed
\(\epsilon>0\) and all sufficiently large \(q\),
this rules out even-Frobenius contacts at primes
\[
          q^2<p<q^2+(4-\epsilon)\log q/\log\log q .
\]
If an upper and a lower orbit both contact at the
same even-residue prime, their common degree \(f\)
(from the relative restriction, #305/#811)
occupies \(2f\) distinct roots of \(P_\delta\).
Then \(q^2\le\delta^{\delta/4}+1\), giving the
corresponding mixed exclusion with \(8-\epsilon\).
The same reasoning works for any number of disjoint
reciprocal orbits of the common size. Odd-residue
nonreciprocal contacts are not excluded.

The exact small-gap checker, using
\(q^2\mid\Phi_f(\delta)\) and \(f\mid q-1\),
handles all even \(\delta\le32\) with \(f\le\delta\).
(The divisor \(\Phi_f\) follows from the exact
residue order \(f\) modulo \(q\), as \(q\nmid f\).)
The only prime candidates are
\((\delta,f,q,p)=(8,2,3,17),(18,4,5,43),(28,22,23,557)\).
All three fail even the short gcd with \(X^{q^2}-1\).
This is a fixed-gap statement for every \(q\), not
a cutoff on tested degrees.

Replay `python3 Yamamura/Research/check_short_palindromic_gap.py`.
The checker compares direct reflected harmonic
polynomials, the short quotient, exact factorizations
for the enumerated gaps and a genuine reciprocal
control \(n=21,p=41\). The full growing-gap argument
uses (1) and elementary Frobenius/degree arithmetic;
it is not a solution of global simultaneous
collision or of the whole above-degree sector.

## Complementary below-degree result: the top-minus-one band

At tame odd \(p\le n\) normalize by the largest
\(p\)-power \(P\le n\), write \(b=\lfloor n/P\rfloor\),
and let \(x\) be an odd-order root in the reduction
(after raising to \(P\), which is a Frobenius
permutation). The leading value is a scalar times
\(S_b(x)=\sum_{j=1}^b x^j/j\). It has no constant.
Set \(s=p-1-b\). The same finite-interval reflection
shows
\[
             S_b(x)+x^p S_b(x^{-1})
                   = S_s(x)+x^p S_s(x^{-1}).          \tag{3}
\]
For \(b=p-2\), so \(s=1\), this is \(x+x^{p-1}\).
It cannot vanish at an odd-order root: otherwise
\(x^{p-2}=-1\). In this band one therefore has **no
reciprocal pair**, in any odd degree and at any
tame odd prime. In a prime-power conductor, even
Frobenius would force inversion, so even degree is
excluded too. At a contact the shortcut is
\(S_b(x^{-1})=x^{1-p}(1+x^{p-2})\), giving its
inverse angular character by an explicit cyclotomic
unit when \(x^{p-2}\ne1\), or by \(2\) otherwise.
It is not a uniform angular sign across all primes.

There is a relative-lift version for every \(s>0\).
Let \(R\mid\operatorname{ord}(x)\) and suppose
\([\mathbb F_p(x):\mathbb F_p(x^R)]=R>s\).
If \(x\) and \(x^{-1}\) both contact, then
(3) vanishes. In the power basis over \(y=x^R\),
the two exponent intervals \(1,\dots,s\) and
\(p-s,\dots,p-1\) each have distinct classes mod \(R\).
Since no coefficient is zero, the two intervals
must agree mod \(R\). A nonempty proper consecutive
interval in a cyclic group has a unique start
(its predecessor is outside), so \(p-s-1\) is
divisible by \(R\).
Matching the coefficients at the first and last
residues then gives
\[
         1+c/s=0,\qquad 1/s+c=0,\qquad
         c=y^{(p-s-1)/R}.
\]
For \(s\ge2\) these imply \(s^2=1\bmod p\), impossible
because \(2\le s\le p-2\); for \(s=1\) they give
\(c=-1\) of impossible even order. Thus in the
uppermost leading bands with \(s>0\) the relative
degree of any reciprocal block is at most the
number of **missing** coefficients \(s\), not just
the \(b\)-degree bound. Lean checks the extreme-row
identity and exact one-term trace; the basis
argument is written above.

As an actual control, \(n=5^{58},p=11,b=9=p-2\) is
strict Q3 and has two contacts \(3,9\) of order 5,
neither reciprocal. Their depth-one normalized
units are \(9,10\), and the regular norm is 4,
so the full angular unit \(8\bmod11\) is nonsquare.
This is an explicit independent witness at a
known-type large degree, not a pointwise theorem in
all even powers. Both actual roots, lifts and the
regular unit are tested in the checker.

### A quantitative half-band constraint on a large relative lift

There is also a quadratic bound, with no dependence
on the total degree \(n\). In the below-degree setting
put \(t=\min(b,p-1-b)\), and assume \(t>0\).
If an odd-order reciprocal pair occurs and
\([\mathbb F_p(x):\mathbb F_p(x^R)]=R\) with
\(R\mid\operatorname{ord}(x)\), then
\[
                     R(R+4)\le 8t .                 \tag{4}
\]
In particular the allowable relative lift size near
the top band has a **square-root** bound in the
number of missing leading coefficients. This
complements the degree-only bound in the opposite,
small-leading-band direction.

To prove (4), use (3) with either short range \(t\),
so the signed sum over \([1,t]\) and \([p-t,p-1]\)
vanishes, with respective signs + and −. These two
intervals are disjoint. If \(R>t\) and \(t\) is the
lower band, the degree bound already excludes the
contact. If \(t\) is the short upper complement,
the matched-block argument above excludes \(R>t\).
So assume \(R\le t\). For \(r=1,\ldots,R\), write each
term in its unique form \(r+uR\), and let \(A_r,B_r\)
be the integer index sets \(u\) in the two intervals.
They are disjoint and \(A_r\ne\varnothing\).
As \(r\) increases, the first block's upper endpoint
crosses just one breakpoint, and the second block's
lower and upper endpoints cross at most one each.
Thus there are at most four consecutive segments
on which both sets are fixed. For a segment of length
\(L\) write \(K=|A_r|+|B_r|\).
Using the power basis over \(y=x^R\), the
vanishing conditions are zeros at its \(L\) distinct
residues of
\[
          \sum_{u\in A_r}\frac{y^u}{Z+uR}
              -\sum_{u\in B_r}\frac{y^u}{Z+uR}.
\]
The poles are distinct, since \(R<p\) and relevant
indices lie below \(p\); denominators at the tested
residues are nonzero. Its numerator is nonzero by
any one pole and has degree at most \(K-1\), so
\(L\le K-1\). Summing \(LK\ge L(L+1)\) across the
segments gives \(2t\ge R+\sum L^2\ge R+R^2/4\).
The last budget inequality is Lean-checked.
Exact finite controls verify the residue partitions
and lengths; the finite-field basis argument is a
general proof, not an extrapolation from those checks.
