# Whole leading bands with odd nonsplit residue degree

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7566030201)),
#396/#479/#485/#486/#487. Mathematical research, exploration. The new
point is an exact odd valuation from a **single nonsplit orbit** of
three or five active geometric traces, with no assumption that a
degree-one or two-trace witness exists. There is no degree bound
within either of the bands below.

## Odd-orbit criterion and spacing of exceptional cutoffs

Let \(p\) be odd and coprime to \(n\), put
\(a=\lfloor\log_p n\rfloor\ge2\), \(D=\lfloor n/p^a\rfloor\)
and \(C=\lfloor n/p^{a-1}\rfloor\). Work in an unramified
splitting completion for the \(n\)-th roots of unity.
For every such \(z\),
\[
 p^a F_n(z)\equiv
 p\sum_{j=1}^{C}\frac{(z^{p^{a-1}})^j}{j}\pmod{p^2}.
\]
Only indices divisible by \(p^{a-1}\) survive, and the constant
vanishes. The power \(z\mapsto z^{p^{a-1}}\) is Frobenius, which
preserves valuations. Modulo \(p\), the only possible roots
among the nonidentity \(n\)-th roots are zeros of
\(\sum_{j=1}^D X^j/j\).

Suppose \(D\) is even, and the latter polynomial is a nonzero
scalar times \(Xg(X)\), with \(g\) irreducible of odd degree
\(f=D-1>1\). Let its nonzero roots over \(\mathbb F_{p^f}\)
have multiplicative order \(d\). If \(d\mid n\), they constitute
one eligible orbit, and the unramified lifts are exactly the
roots of the unique lifted monic factor \(G\mid X^d-1\).
If the remainder of \(p\sum_{j=1}^C X^j/j\) modulo \(G\)
is nonzero modulo \(p^2\), each of the \(f\) selected roots has
valuation exactly 1. All other factors are units. Thus
\(v_p(\operatorname{Res}(\Psi_n,LF_n))=f\). If \(d\nmid n\),
the resultant is a unit at \(p\).

Even without a full cutoff certificate, failing cutoffs are
spaced by at least \(f+1\). Indeed for two cutoffs
\(pD\le C_1<C_2<p(D+1)\) no summation index in the difference
is a multiple of \(p\). If both remainders vanish mod \(p^2\),
subtract, divide by \(p z^{C_1+1}\), and reduce modulo \(p\).
One gets a nonzero polynomial of degree \(C_2-C_1-1\) over
\(\mathbb F_p\) vanishing at a root of \(g\). Thus
\(C_2-C_1-1\ge f\), giving at most
\(1+\lfloor(p-1)/(f+1)\rfloor\) failing cutoffs. This spacing
argument is general but does not produce a prime for a given
degree.

## All-depth branching bound and an aggregate multi-orbit criterion

Fix a tame root \(z\) whose reduction has degree \(f\) and is a
root of the short log in leading digit \(D\). Write
\(T_{k,C}=p^{k-1}\sum_{j\le C}X^j/j\) for the general
\(k\)-digit polynomial, with \(Dp^{k-1}\le C<(D+1)p^{k-1}\).
Its \(p\) children are labelled \(pC+t\) for \(0\le t<p\).
There is an exact compatibility
\[
 T_{k+1,pC+t}(z)\equiv T_{k,C}(z^p)\pmod{p^k},
\]
since only the indices divisible by \(p\) contribute. Frobenius
preserves vanishing, so a child vanishing modulo \(p^{k+1}\)
can only descend from a parent vanishing modulo \(p^k\).
For two surviving children the difference again has only
unit denominators after division by \(p^k\); factoring the
least power of \(z\) gives a nonzero polynomial of degree
one less than the gap in the child labels. So the same spacing
\(f+1\) applies **at every depth**.

In particular, with \(b_f=1+\lfloor(p-1)/(f+1)\rfloor\), at most
\(b_f^{k-1}\) of the \(p^{k-1}\) cutoff intervals in a fixed
leading digit can have this one orbit of depth at least \(k\).
Equivalently, for normalized leading ratios in \([D,D+1)\),
the union of depth-\(k\) intervals has relative length at most
\((b_f/p)^{k-1}\). This is a bound on leading ratios, not on the
number of prime squares with a specified leading ratio.

For a fixed modulus class of \(n\) selecting tame orbits of
degrees \(f_1,\dots,f_t\), the union bound shows that at least
\[
 p-\sum_{i=1}^{t} b_{f_i}
\]
second cutoffs have depth exactly one in **every** active orbit
when this number is positive. If the sum of the \(f_i\) is odd,
all those cutoffs give an exact odd witness. This extends the
one-orbit spacing to a multiple-orbit sufficient criterion without a
second-digit resultant computation; it still requires the actual
degree to land in one of the successful cutoffs. No independence
of the local events, or of the selected degrees, is assumed.

## Two entire leading-digit bands

The following exact cases have **no** failing cutoffs:

| \(p\) | \(D\) | \(g\) over \(\mathbb F_p\) | \(d\) | All tested cutoffs \(C\) | Exact \(v_p\) when \(d\mid n\) |
|---|---|---|---:|---|---:|
| 13 | 4 | \(X^3+10X^2+2X+4\) | 549 | 52–64 | 3 |
| 11 | 6 | \(X^5+10X^4+7X^3+2X^2+3X+6\) | 80525 | 66–76 | 5 |

The exact lift mod \(p^2\) is respectively
\(X^3+88X^2+132X+147\) and
\(X^5+120X^4+29X^3+46X^2+3X+94\).
For both rows the verification checks the short log factorization,
the lack of linear roots for \(g\), and \(g\mid X^{p^f}-X\).
Since \(f\) is prime, these facts prove irreducibility:
the irreducible factors' degrees divide \(f\) and cannot be one.
The order is verified by powering modulo \(g\), using
\(549=3^2\cdot61\) and \(80525=5^2\cdot3221\);
the listed lifts reduce to \(g\) and divide \(X^d-1\) mod \(p^2\).
Every marked remainder is coefficientwise zero mod \(p\) and
nonzero mod \(p^2\), giving the claimed exact valuation.

The inverse of a marked root cannot lie in the same Frobenius orbit:
the orbit size is odd and \(d>2\), so inversion would give an
order-two permutation of that cyclic orbit. Its inverse is not a
root of the short log. Therefore each of the \(f\) marked roots
corresponds to a distinct active **real trace** with no reciprocal
overlap; the real residue degree is again \(f\). The rational
valuation is odd despite the collision of 3 or 5 geometric roots
in the primitive pencil (at its test value). A rule that discards
every prime with more than two active roots therefore discards
these valid witnesses. Other primes may still witness those degrees.

## Restriction on a degree-dependent valuation selector for prime squares

For \(n=q^2\), let \(\ell\) be the least odd prime factor of \(q-1\)
(or regard \(\ell\) as infinite if there is none). Suppose
\(p\ne q\) is a prime at most \(q^2\), and let \(D\) be its leading
digit as above. If \(p\not\equiv1\pmod q\) and \(D\le\ell\), the
primitive trace norm has **zero** valuation at \(p\), not merely
even valuation. Indeed, a nonzero primitive trace depth requires
that the two reciprocal roots lie in distinct Frobenius orbits;
if the multiplicative order of \(p\) modulo \(q^j\) is even for
\(j=1,2\), cyclicity implies that its generated subgroup contains
\(-1\), and the two depths are equal. If the order is odd and
\(p\not\equiv1\pmod q\), already the order modulo \(q\) is at
least \(\ell\). Such an orbit cannot occur in the leading log
after removing its zero root, since its degree is \(D-1<\ell\).
Only the valuation is excluded; a nonsquare local unit can still
witness the target.

For \(p<q\), since \(a\ge2\) we have \(D<p\) and
\(Dp^2\le q^2\), hence \(D^3<q^2\). Thus whenever
\(\ell^3\ge q^2\), **all** smaller primes are silent for the
odd-valuation route (including the dyadic prime in Q3 by earlier
work). This holds in particular for a prime \(q\ge11\) for which
\((q-1)/2\) is prime. In this safe-prime case, for
\(q^2/(\ell+1)<p\le q^2\) only primes \(p\equiv1\pmod q\) can
contribute a primitive valuation. The statements are per degree;
no infinitude of safe primes is assumed.

## Consequences for Q3 odd squares

For an odd square the target squareclass is the squareclass of
\(\operatorname{Res}(\Psi_n,LF_n)\), via \(F_n'=\Psi_n\).
The hypotheses above hold at the actual Q3 degrees
\(1281^2=1640961\) and \(1336715^2=1786806991225\),
respectively. Both bands yield infinitely many Q3 odd squares.
For each row, fix one interior cutoff \(C\), for example 57 or 68,
and take the bands \([C p^{a-1},(C+1)p^{a-1})\). Density of the
fractional parts of \(\log_2(C)+(a-1)\log_2(p)\) gives infinitely
many bands with lower normalized binary ratio in (1.55,1.65).
Their relative widths \(1/C\) keep the whole bands in Q3.
Their square-root intervals tend in length to infinity. Take
\(s\equiv183\pmod{2\cdot13\cdot183}\) for the cubic band,
and \(s\equiv16105\pmod{2\cdot11\cdot16105}\) for the quintic band.
The degrees \(s^2\) are odd and prime to \(p\); respectively
\(549\) and \(80525\) divide them, as required.

Run `python3 Yamamura/Research/check_odd_residue_leading_bands.py`
with python-flint 0.9.0. The finite quotient-ring core is also
checked in Lean, while the link to unramified values and the
infinite-family argument are written proofs. These fixed-prime
families do not settle arbitrary Q3 prime squares or composites.
The global unresolved obligation is to force an odd valuation
for a prime selected from the degree, or bypass such a selection.

## Lean verification status

`Yamamura.Research.OddResidueLeadingBands` compiles under Lean 4.36 and is kernel-checked: cubic and quintic order/band certificates at 13 and 11, Q3 square controls, and the finite cutoff-spacing count `spaced_child_count` — at most `b_f^(k−1)` cutoffs sustain a fixed degree-f orbit to depth k. Registered as graph node `odd-residue-leading-bands-input`. Global p-adic and infinite-family arguments remain paper proofs.
