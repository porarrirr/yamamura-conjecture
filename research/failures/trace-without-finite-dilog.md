# The first filtered trace does not determine the angular digit

Refs #1, #663, and the accompanying fully split trace lift.
Rejected shortcut: at a singular root in the fully split
sector p=kn+1, compute the finite log using the small-order
trace of Z^p modulo p³, divide by p, and use this as the
actual value of the original rational truncated log modulo
p² without adding the harmonic (finite-dilog) correction.

The exact binomial quotient has the additional term
p Σ_(j≤n) H_(kj−1) X^j/j. At actual n=67², p=17957,
the unique upper singular root 16140 has a naive
divided digit 12815 with negative character, but its
true divided digit 6958 has positive character. Thus it
is not just a change of representatives. This control
is outside strict dyadic Q3.

An actual **Q3-degree but shifted-polynomial** control
makes the consequence larger. At n=79², constant
568057, p=37447, the two singular roots are 27003 and
9496, and the regular resultant residue is 28664.
The two corrected digits are 21462 and 14890. The
trace-only digits are 24543 and 14809. The product of
the regular residue with the corrected digits is
square, whereas its product with the trace-only
digits is nonsquare. Both sets of digits are nonzero;
the error is entirely angular. This is not a new
globally square case or a counterexample to the
constant-one conjecture. Independently, a homogeneous
nonzero solution of the pointwise finite dilog
Möbius equations is displayed in the strategy note,
whose coset trace shows that those equations alone
cannot recover the missing digit generically.

Replay: python3 Yamamura/Research/check_fully_split_trace_lift.py
(replays the actual gcds, trace quotient, corrected digits,
and the shifted regular resultant independently).
