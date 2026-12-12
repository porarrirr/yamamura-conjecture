# The full upper parity word at 113² is not primitive-silent

[Follow-up scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7648076719).
Companion to the actual coarse [order caps](q113-upper-order-caps.md)
and to the full-lift probe in #732. No additional large integer
calculation is needed for this consequence of the actual caps.

Let (q=113, n=q^2), and let (A=L F_n). Work at any rational prime
p dividing the actual upper norm. The established order caps,
no-relative-growth gate, and bounded search give (p>n) and full
splitting already at conductor (q^2). Real primes are represented
by inverse pairs of roots. Let the fine word (w) record the
valuation parities of (A(z)A(z^{-1})) in the real field of
conductor (q^2), at the primes over p.

The real Galois group has order (6328=8cdot7cdot113).
Its order-(791) subgroup blocks identify by CRT with
113 wild rows and seven tame columns. Each column is the whole
wild fibre over a single coarse real place of conductor (q).
The relative norm of (A(z)A(z^{-1})) to that coarse real field is
(D,c(D)), where D is the completed actual carry from #730.
Full splitting implies that a coarse valuation is the sum of the
fine valuations in its column.

## Two actual restrictions on each rectangle

**There is an empty column.** A block projects to one order-seven
coset of coarse real places. The order-seven moment cap and the
conjugate-cell cap give a zero-depth branch in every such coset
(see the coarse note). Fine valuations are nonnegative, so every
fine place above that branch has valuation zero. This is stronger
than a zero coarse parity bit.

**No column is full.** Fix a coarse real place, represented by
(y,y^{-1}). The conjugate-cell cap forbids any positive upper
contact over (y) and any positive upper contact over (y^{-1})
at the same rational prime p. Indeed these would make D vanish
in both conjugate K-places, hence its odd-subgroup norm (eta)
in both conjugate E-places, contradicting the exact gcd 256.
Thus any positive contacts in this real fibre have one complex
orientation. If the whole 113-point real column had odd depth,
then all q roots of (X^q-y), in the selected orientation,
would vanish under (F_n).

That cannot happen at any (p>q^2). Dividing the actual harmonic
polynomial by (X^q-y), vanishing of a full fibre would give
[
 sum_{j=0}^{q-1}rac{y^j}{r+qj}=0
 quad	ext{for all }r=1,ldots,q-1 .
]
The polynomial numerator after clearing the q denominators has
degree at most (q-2), since (sum_j y^j=0). Its value at (r=0)
is (prod_{k=1}^{q-1}qk
e0): only the (j=0) numerator term
survives. All displayed denominators at the positive r are units
since (p>q^2). This is the same actual Cauchy obstruction as the
no-order-growth gate, here applied **inside a fully split fibre**.
In particular every fine column has at least one zero parity bit.

## Consequence at the full conductor

The kernel of the primitive projection
[
 mathbb F_2[T]/(T^{6328}-1) longrightarrow mathbb F_2[T]/(Phi_{791}(T)^8)
]
is the sum of the period-56 and period-904 spaces, with intersection
period 8 (as in the [two-axis calculation](two-odd-axis-silence.md)).
Therefore in every block a silent word has the additive form
(w(i,j)=u_i+v_j). The empty column makes all row margins equal.
Every column is now constant along the wild rows, and none can be
all one, so every column is zero.

Thus **at every rational upper prime of the actual 113² polynomial,
a nonzero fine valuation parity word has a nonzero full primitive
component**. This is stronger than the coarse criterion: it also
rules out a hidden wild parity word whose coarse norm has even
parities. As a separate consequence, each 113-by-7 block has at most
six active columns and at most 112 positive-depth branches in each
such column. None of these statements says that an arbitrary
angular multiplier is a unit in the primitive quotient.

The rectangular implication and the elementary finite dimension
numbers are Lean-checked in `UpperWildSilence.lean`. The field
attachment above is written mathematics relying on the pinned
actual order-cap computation, and uses no square-discriminant
hypothesis. For a general prime q with odd part of q−1 an odd
prime, the same argument is conditional on the corresponding
actual moment and conjugate-cell cuts and on having no small
upper supports. A universal way to force those hypotheses, or a
different arbitrary-q witness, remains unproved.

## A uniform transfer test that does not assume a single tame odd axis

In general let (M=(q-1)/2=2^t m) and let (C) be the tame
primitive-primary quotient
(mathbb F_2[T]/(Phi_m(T)^{2^t})). By CRT
(C_{qM}simeq C_q	imes C_M). Within the product group
ring, project all q wild slices to C. The full primitive-primary
component is their resulting (C[S]) polynomial modulo
(Phi_q(S)=1+S+cdots+S^{q-1}): one retains exactly the
primitive tame odd frequencies and the nontrivial q frequencies.
This uses (gcd(q,M)=1) and the same 2-primary multiplicity in
the tame and full groups. The wild polynomial is separable over
(mathbb F_2) as q is odd.

If the fine word is silent, that polynomial (of degree at most
q−1) is a constant multiple of the monic (Phi_q), even over
the possibly nonreduced ring C. All q projected slices are
identical. Their sum is the projected coarse word. Consequently
if the coarse primitive component is nonzero but the fine
one is zero, **every wild slice is nonempty**, so the fine
support has at least q distinct positions. This general transfer
test alone is weaker than the actual q113 exclusion above, but
does not require the one-axis tame hypothesis. It does not assert
that the coarse primitive component is nonzero at an arbitrary
harmonic witness.
