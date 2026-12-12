# Inert relative fibres do not give an independent sign ratio at a sole square-local parent

[Scope #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7651683139). Follows #765 (local sign ratio) and #783 (parent support gates). The result cuts a specific type of contribution to the simultaneous sign equation, not the whole set.

## Exact ratio after relative Frobenius jumps

Let n=q² for an odd prime q and let p≠q be odd.
Use the parent coordinate y=x^q in the upper conductor,
and the original root y in the lower conductor. Write
(f=operatorname{ord}_q(p)).
Assume (v_q(p^f-1)=1), so the relative Frobenius degree
on every upper parent fibre is q. Indeed over F_(p^f),
Frobenius fixes every nontrivial q-th root and acts on
each q-fibre as a nontrivial rotation of order q.
For each parent orbit let (e_y,d_y) be the respective
lower and upper normalized critical depths, with zero
meaning no contact. In the q-fibre all q upper depths
are exactly d_y by Frobenius conjugacy.

The relative contribution to the full valuation is
(f(e_y+q d_y)). The ratio of the original Hasse signs
is exactly
[
 epsilon_U/epsilon_V =
 prod_{[y]} chi_p!left(N_{mathbf F_{p^f}/mathbf F_p}(1-y)ight)^{e_y+d_y}.
]
In fact #765 gives the character of the factor
(g_{mathrm{odd}}(1)) over all odd-depth geometric
contacts. The product of (1-x) over an upper
q-fibre is (1-y), by evaluating (X^q-y) at 1.
Thus a parent where the depth parities agree has
no effect on the ratio, even when carrying odd depth
in both packets. This conclusion requires no bounds
on depth or on the number of parent orbits.

### A vertical-only collision in an inert relative profile

If the Smith gate of #783 is off and there is a
collision, there is precisely one geometric vanishing
parent coordinate. This parent is rational over F_p,
so f=1. If the determinant is locally square, its even
valuation forces (e_yequiv d_ymod2). Therefore
both Hasse signs agree at this p; it cannot by itself
contribute (−,+).

More strongly, if the lower weight is a unit, then
d_y is even, every positive depth is even, and both
signs are +1: the trace Gram blocks become unit by
square rescaling, and their Hilbert symbols at odd p
are trivial. This applies whenever the lower and upper
norms are known coprime at the prime. If both depths
are odd, a ratio of +1 does not force either sign
individually. The rational trace controls below exercise
both (+,+) and (−,−) with locally square determinant.

For an actual harmonic weight at p≤n in the
rational-parent jump case, the upper contact is
excluded already: p≡1 mod q implies p>q, so leading
exponent is one and the short leading polynomial has
degree <q. It cannot contain the length-q orbit.
Thus the new sign-neutrality issue in that case lies
above n. Fully split upper fibres (no jump) and the
horizontal gate are not automatically neutral.

### Universal even-parent angular character

When f is even, set r=p^(f/2), so (y^r=y^{-1}).
Thus ((1-y)^{r-1}=-y^{-1}). With q odd,
(qmid(r+1)/2), and
[
chi_p(N(1-y))
=(1-y)^{(r^2-1)/2}=(-1)^{(r+1)/2}.
]
This depends only on r mod4, not on the parent
orbit. It simplifies the sign-ratio selection when
several even-degree parents can contribute, but even
total valuation no longer forces individual parity
matching when f is even.

## Verification
Replay `python3 Yamamura/Research/check_inert_parent_hasse_ratio.py`
and `python3 scripts/verify.py`. Ninety-nine exact residue-field
norm character controls and full synthetic cyclic Gram
diagonalizations verify the sole-parent consequences,
including both equal signs with square local determinant
in the cross-contact case. These weights are synthetic,
not examples for the constant-one polynomial. Lean verifies
the parity, square marker and exponent identity. The
relative-field and trace-Hasse connections are written.
