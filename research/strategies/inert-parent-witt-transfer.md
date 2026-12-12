# Both Hasse invariants descend through an inert relative prime-square fibre

[Scope #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7651752514). Follows #765, #783 and #784. The previous inert-fibre result controlled the ratio; this keeps both individual Hasse signs and their local determinant. The fully split relative sector is not covered.

Let n=q² with q an odd prime and p≠q odd. Put
f=ord_q(p) and assume (v_q(p^f-1)=1). Thus the relative
Frobenius has order q in every fibre of the map x↦y=x^q
from the upper to the lower conductor. Let (L=A(y))
be the actual lower weight, (U=N_{m rel}(A(x))) the
relative upper norm, and (delta=(-1)^{(q-1)/2}).
Write (T_c) for the rational-local trace form with
weight c in the parent conductor-q algebra. Then the two
actual full forms are isometric over Q_p to
```
T_L          ⊥ T_(δ U)          ⊥ H^h ,
T_((1-y)L)   ⊥ T_(δ (1-y) U)    ⊥ H^h ,
h=(q−1)^2/2 ,
```
respectively, with H a hyperbolic plane. The first two
summands alone have the **same determinant squareclass
and Hasse invariant** as each original form, since h
is even and p odd. The statement holds regardless of
local squareness, and at arbitrary positive depths.

## Local proof

At each degree-f parent field K, its upper fibre is a
single unramified extension E/K of odd degree q.
The trace form with a unit coefficient u is unimodular.
Its determinant is the residue norm of u times the
trace-pairing discriminant. The latter is a square:
over the residue field the Frobenius permutation of
the q geometric embeddings is an odd-length cycle,
so acts evenly on the Vandermonde. A nonsingular
odd-dimensional quadratic form over a finite field
of odd characteristic splits into hyperbolic planes
and a line; the isometry lifts to the unramified
integer ring by Hensel (equivalently lift successive
unit pivots and isotropic pairs). The leftover line
has squareclass (delta N_{E/K}(u)), the sign δ
accounting for the determinants of the removed planes.

For an arbitrary coefficient (p^d u), each removed
plane is again hyperbolic after scaling, and the
remaining line has the same squareclass as
(delta N_{E/K}(p^d u)) since q is odd. For the second
trace form use (N_{E/K}(1-x)=1-y).
Transferring a hyperbolic plane across an unramified
parent field of degree f gives f hyperbolic planes:
the two isotropic halves pair by the perfect trace
pairing. Sum these over all parent fields, whose
degrees sum to q−1, giving h planes. Since
h=2((q−1)/2)^2, their determinant is 1 and their
Hasse invariant is 1 at odd p (the symbols on units
−1 and −1 are trivial). The cross determinant
symbol is also trivial, which proves the claim.

For example, at a collision prime where the lower norm
is a unit and the full determinant is locally square,
the two old signs depend only on the **single parent
upper weight** (delta U) and its twist (delta(1-y)U):
the two lower unimodular forms have trivial Hasse and
cross symbols there. This applies on the upper support
of actual 79² under the jump condition by #785's
complete cross-packet coprimality, even when multiple
parents contribute. It reduces the local computation
to dimension q−1, not an incompatibility proof.

## Verification
Replay `python3 Yamamura/Research/check_inert_parent_witt.py`
and `python3 scripts/verify.py`. The exact checker compares
64 full versus compressed Hasse signs with independently
built trace Grams, over eight tame relative-jump pairs
including parent degrees 1,2,4,6. The weights are
synthetic, not harmonic counterexamples. Lean checks the
even total number of hyperbolic planes and norm-depth
parity; the Witt isometry argument is written as above.
