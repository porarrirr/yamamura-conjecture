# Marked cyclotomic odd-valuation isolation is false in the hard quarter

Refs #1, #96, #172, #231, #235; candidate mathematical refutation, not a counterexample to Yamamura itself. See [proof and exact arithmetic](../strategies/marked-cyclotomic-collision-band-five.md).

Rejected auxiliary claim: for every odd square n in the third dyadic quarter with 9|n, any prime p of negative (2/p) and odd valuation in R_3 or R_9 either has no other odd-valuation incidence among the cyclotomic norm factors, or detects a nonsquare local discriminant through its remaining unit.

Counterexample: n=3579^2=12809241, p=19. Both R_3 and R_9 have valuation one, every other R_d is a unit, and the discriminant is a square in Q_19. Indeed the normalized critical residues at the two roots are 76 and 342 modulo 361, and the remaining nonsingular product is 18 mod 19; dividing the normalized product by 19^2 gives unit 4. Both vertices are marked under #96's mod-8 classification. The phenomenon occurs for infinitely many hard-quarter odd squares by irrational rotation and the A=98 leading-prefix construction in the strategy note. The same seed has a valid independent second-band witness at 2069 (#151), so this is only a refutation of the auxiliary isolation claim.

Replay: python3 Yamamura/Research/check_marked_cyclotomic_collision.py. Exact standalone arithmetic passed in Python 3.13.5; Lean 4.36.0, cache, project tests and verifier not run (toolchain unavailable). The proof and bridge are prose candidates, pending independent review. The global pointwise witness obligation remains open.
