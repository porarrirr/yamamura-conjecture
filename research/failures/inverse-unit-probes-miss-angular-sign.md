# A new global unit need not see a hidden first Hasse sign

**Rejected upgrade.** At a square local determinant with an inverse-Frobenius stationary orbit, allowing arbitrary cyclotomic-field units instead of just circular units always supplies an angular character beyond the two Hasse signs.

**Exact obstruction.** At the original constant-one degree $n=5^{142}$ and $p=19$, the only stationary orbit is quadratic, with normalized depth 1, angular norm 8, regular norm 2, and full leading unit 16. The actual Hasse pair is $(-,-)$. Every global unit of the order-5 field is a square at this inverse prime; even the anti-real type is locally square because $19\equiv3\bmod4$. Conjugation-symmetric probes that are units here are therefore silent. This is independent of the size or generation of the unit subgroup.

**Replacement.** A real probe of valuation one at the selected real place detects the norm of the leading harmonic unit, not its depth parity. The exact probe at $t=4602$ exposes an outside nonsquare, independently verified for the entire discriminant, at 222979. The general transport only guarantees a nonsquare at one external real place. See [the proof and exact certificate](../strategies/inverse-angular-unit-ceiling.md), for the still-open root issue [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1).

**Further rejected implication.** Even with a single external prime in the real probe norm and no stationary factors at that prime, a nontrivial real-place unit need not give a full rational nonsquare. For the same fixed degree, the probe $t=10302$ has norm $19\cdot1117279$ and nonsquare angular unit 851958 at the selected exterior place of 1117279. Its full normalized determinant unit is the square 961755. Other conductor units can compensate without any stationary roots at this exterior prime.

Replay: python3 Yamamura/Research/check_inverse_angular_unit_ceiling.py.
