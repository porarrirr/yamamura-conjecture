# From nonsquare discriminant to the fixed Galois-group goal

Scope: formalization for [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1), outside the selected route. This checks the consumer of a nonsquare witness, not a new claim of the arithmetic witness's existence. It is the general discriminant route recorded in the [literature note](../literature.md); the modular arithmetic in [#92](https://github.com/porarrirr/yamamura-conjecture/pull/92) and the complex-conjugation route in [#88](https://github.com/porarrirr/yamamura-conjecture/pull/88) and [#106](https://github.com/porarrirr/yamamura-conjecture/pull/106) are separate.

For a separable polynomial of positive degree, enumerate the distinct roots in the splitting field. The determinant of their Vandermonde matrix changes by the sign of the root permutation under an automorphism. The discriminant is its square times the leading coefficient to the power (2(n-1)). The Lean proof checks this identity against Mathlib's actual `Polynomial.discr`: use the derivative resultant, evaluate the derivative at each root and pair the two orientations of each root difference. This accounts for the sign and removes one extra factor of the leading coefficient in the resultant.

If all Galois permutations were even, the leading-coefficient-scaled determinant would be fixed by all automorphisms, hence belong to the base field. This would make the discriminant square there. If the action already contains the alternating group, adding one odd permutation gives the entire symmetric group. In characteristic zero the discriminant hypothesis itself gives separability using the derivative resultant. Degree one is handled separately because its discriminant is square.

The exact fixed-target reduction is `Yamamura.Research.DiscriminantGaloisBridge.conjecture_of_alternating_and_nonsquare`. Its hypotheses, each restricted to degrees above one, are (1) nonsquareness of the rational discriminant and (2) containment of the alternating group in the natural root action. The pointwise form is `yamamura_of_alternating_and_nonsquare`.

The two remaining obligations are distinct: formalize the published alternating-containment argument, and find pointwise discriminant witnesses for the degrees not covered by the known arguments, notably the hard odd-square cases. No arithmetic witness or containment is assumed proved by this module.

Replay with Lean/Mathlib 4.36.0: `lake exe cache get`, `python3 -m unittest discover -s tests`, then `python3 scripts/verify.py`.
