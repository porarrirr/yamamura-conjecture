# Factor-free cross-support tests with a streamed binomial fibre

[Scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7649195548).
Refs #660, #719, #723, #730, #746, #748. No fixed target, graph
or tooling changes.

## What is verified

At \(233^2\) the actual lower conductor norm has 18,151,350 bits.
Every rational prime dividing that norm has **exactly one**
geometric lower critical root, and it is rational modulo that
prime. The only lower prime through the degree is 467, with
depth one. Thus no shared support below the degree can cancel
a lower valuation there (the upper unit follows either from
#746 at 467 or from the order-jump exclusion).
The all-size upper cross exclusion at \(233^2\) is **not run**;
in particular no claim is made of gcd one at that degree.
This is an exact lower singleton certificate, not an inference
from the earlier assertion that all lower primes split.

The streamed cross algorithm independently completed **all**
phases at 41², 59² and 83², reproducing the known zero common
support and a nonsquare lower norm at each. It used no exact
integer upper norm or degree-\(q^2\) dense modular carry.
Ordinary checks at 5², 7², 11² and 13² compare directly
against exact upper integer resultants. The work provides a
uniform algorithmic reduction; it does not prove that all
lower supports are singleton or all upper cross norms are units.

## Prime-support gcd tree

Given two polynomials over \(\mathbb Z/M\), partition \(M\)
into pairwise coprime factors supported on *entire prime-power*
parts of \(M\). Store a residue gcd polynomial per piece,
required to be correct over every underlying field \(\mathbb F_p\),
not necessarily over \(\mathbb Z/p^v\). In a Euclidean step
a unit leading coefficient permits ordinary remainder. A
nonunit yields \(g=\gcd(M,\mathrm{lc})\); saturate \(g\)
relative to \(M\) (multiply by common factors with the remaining
quotient until coprime). In the supported piece the leading
term disappears in every underlying field, and in the
complement it is a unit. Recurse on the pieces, or just
drop that term when the entire modulus lies in the first piece.
Termination is by proper modulus splits and degree drops.
This returns precisely the support partition, including
nilpotent degree drops. It does not require primality tests on
large factors. A constant gcd certificate means no contact.

Apply first to the lower input \(A=L_nF_n\) folded on
\(\Phi_q\), with its exact positive norm \(M=W_q\).
A degree-one piece gives a simultaneous lower root \(r\)
at all its primes. On higher-degree pieces this verifier
leaves the upper problem open. For a singleton piece
\(p\mid M\) with \(p\ne q\), the root \(r\bmod p\) has
exact order \(q\). The upper binomial fibres
\(X^q-r^k\), \(1\le k<q\), exhaust the primitive \(q^2\)-th
roots. Each may be tested in the base fibre \(X^q-r\) by
transporting \(X\mapsto X^k\), since \(k\) is coprime to
\(q^2\). The product of the transported values has a zero
in this base fibre iff some phase has a zero. The support
tree or a division-free product over \(X\mapsto rX\)
then tests all bundled phases; it does not falsely merge
prime-power depths at a split. In the product method the
output is scalar over every relevant field because it is
invariant under the nontrivial order-\(q\) rotation. One
exact saturated gcd with this scalar gives its prime support.

Remove (as full prime powers, not just truncations) any
contact pieces from the lower norm. A nonsquare remaining
part which has been tested at every phase gives an actual
odd rational valuation in the full discriminant. This is
valid even when other pieces remain unknown: every \(p\)
in the safe part is outside the support of the entire upper norm.

## Three lower coordinates instead of a full adjugate

The adjugate-coordinate method of #730 is an alternative
to the initial Euclidean partition. In
\(\mathbb Z[X]/(\Phi_q)\) put \(B=\prod_{\sigma\ne1}\sigma A\),
where \(A\) denotes the folded lower polynomial. Multiplication
by \(B\) is the matrix adjugate of multiplication by \(A\),
by \(AB=M\) in the cyclotomic field. At each \(p\mid M\)
its reduction vanishes exactly when the nullity is at least two.
If the nullity is one, \(B\bmod p\) is a nonzero scalar
times \(\Phi_q(X)/(X-r)\). Its constant term is nonzero
because a cyclotomic root is never zero. Consequently the
saturation of \(\gcd(M,B_0)\) is precisely the nonsingleton
piece, and on the remainder the singleton coordinate is
\(r=-B_{q-2}/B_0\) (constant term of \(XB\bmod\Phi_q\)).
No search for a coordinate unit across different factors is
necessary.

To compute \(M,B_0,B_{q-2}\) without a full final adjugate
or full final norm product, form a half orbit \(H\) including the
identity, its twisted complementary half \(R\), and the same
first half \(J\) with the identity removed. For \(HR\), only
cyclic coefficients 0 and \(q-1\) are needed; subtract the
latter from the former to get \(M\). For \(JR\), the same
pair yields \(B_0\), and index \(q-2\) paired with \(q-1\)
yields \(B_{q-2}\). These are ordinary circular dot products
on the half-polynomials. A block implementation forms the
half-orbits without a single dense large-height product.
The construction is an exact integer one; separate small
prime resultant reductions check the lower norm.

## Cauchy row evaluation without full-size inverses

After stripping the prime-power part supported on \(L_n\),
every denominator is a unit on the remaining modulus.
For a binomial fibre parameter \(Y\), the \(j\)-th folded
coefficient (\(1\le j<q\)) is \(L_n N_Y(j)/D(j)\) with
\[
 D(T)=\prod_{u=0}^{q-1}(T+qu),\qquad
 N_Y(T)=\sum_{u=0}^{q-1}Y^u\,D(T)/(T+qu).
\]
Compute \(N_Y,D\) using product-tree numerator merges
\((N_1,D_1),(N_2,D_2)\mapsto(N_1D_2+N_2D_1,D_1D_2)\).
A monic remainder tree evaluates both at \(1,\ldots,q-1\).
All the multipliers/divisors in these trees are relatively
small integer polynomials. To compute \(z/d\bmod M\) for
the resulting small denominator \(d\), choose
\(t\equiv-z M^{-1}\bmod d\) and exactly divide \(z+tM\)
by \(d\). This inverts only modulo the small denominator.
The row of degree zero and the small-prime part use the
ordinary integer weighted sums. This is an algebraic reduction
for *any* input with the indicated consecutive arithmetic
progression of denominators, not a numerical interpolation.

## Replay and limits

Python 3.12, FLINT 0.9, SymPy 1.14. The checker exhaustively
verifies the support-tree output on 300 reproducible mixed
prime-power inputs (2100 prime-field gcds); the direct controls
also compare Cauchy rows against ordinary evaluation.
Reproduce complete all-phase runs with
python3 Yamamura/Research/check_adaptive_cross_support.py --q 41 59 83 --adjugate --cauchy --batch 512 --norm.
The respective times in an overlapping local run were about
8, 60 and 460 seconds; q=83 peak RSS about 2.6 GiB.
Reproduce the separate q=233 lower chart with
python3 Yamamura/Research/check_adaptive_cross_support.py --q 233 --adjugate --lower-only --block 40
(about 572 s, peak 3.3 GiB before independent modular checks).
An optional local cache is a performance checkpoint only, not
a replacement for auditing the lower construction.
The unblocked exact adjugate attempt at q=233 exited 137;
the completed low-memory chart replaced that attempt.

Lean checks the coprime support split, private odd-factor
implication, residue transport, and Cauchy correction algebra,
not the large resultants. The remaining task for q=233 is
to test the fully split upper support against its singleton
chart. The arbitrary-degree cancellation selector remains open.
