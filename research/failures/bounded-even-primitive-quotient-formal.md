# A Lean obstruction to any bounded complementary-quotient policy

This is a formal specialization of the stronger Schur/CRT obstructions
in [#233](https://github.com/porarrirr/yamamura-conjecture/pull/233) and
[#245](https://github.com/porarrirr/yamamura-conjecture/pull/245), using
the actual second-band placement inequalities of
[#546](https://github.com/porarrirr/yamamura-conjecture/pull/546).

For any fixed bound \(K\), there is an odd residue class modulo a positive
even modulus such that, for all sufficiently large roots \(s\) in that
class, **no** even-order plus-one probe with complementary quotient
\(m\le K\) lies in the second band. The detector \(p\) is allowed to vary
with \(s\); this is not a fixed finite prime bank.

Indeed, write \(s^2+1=2dm\), \(p=2dt+1\), with \(d\equiv1\bmod4\).
For sufficiently large \(s\), \(m\le4d\), so #546 forces exponent one and
\(1\le t\le K\). Each candidate has
\[
 mp=t(s^2+1)+m.
\]
For a pair \((t,m)\), put \(A=t+m\). To avoid primes dividing the
current CRT modulus \(B\) and the denominator \(m\), let \(C=Bm\).
The polynomial at \(s=AC\) is
\(t(AC)^2+A=A(1+tAC^2)\).
Any prime factor \(q\) of the second factor is coprime to \(C\) and
divides the polynomial value. Its congruence condition can be added
to the previous progression. An induction over the finite list of
pairs gives a simultaneous progression. Once \(s>qm\) for each assigned
prime, any integral candidate \(p\) is divisible by \(q\) and exceeds
\(q\), so is composite.

Every such progression meets arbitrarily high scales in the strict third
dyadic quarter of the form \(2^{2j+4}\): the root interval
\([5\cdot2^j,21\cdot2^{j-2}]\) lies strictly inside the quarter and grows
without bound. Lean checks a quantitative construction of a root above
any given threshold in such an interval, as well as the CRT progression
and the bounded-quotient obstruction. The exact Python illustration forces the selected
quotients to divide \((s^2+1)/2\), so the failure is not vacuous.

This does **not** rule out small orders, unbounded quotients, other
second-band residues, or the full discriminant conjecture.

## Lean verification status

`Yamamura.Research.PrimitivePlacementCRT` compiles under Lean 4.36 and is kernel-checked: fresh prime divisor construction for quadratic affine candidates, finite formula obstruction, the bounded even quotient obstruction for every `K`, CRT progression high-square placement, and the main theorem — for every `K` and `X` there is a strict third-quarter odd-square root `s ≥ X` at which all plus-one primitive probes with complementary quotient `m ≤ K` are impossible. Registered as graph node `primitive-placement-crt-input`. This excludes only the restricted selector; growing probes and full discriminant claims remain unformalized.
