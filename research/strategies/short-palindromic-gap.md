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
