# A kernel-checked band-two detector bank for actual odd squares

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7577767749)), #106, #202, #302, #532, #539, #541. Stacked on #541, with the exact #106 `PAdicBandReduction.lean` dependency at `e181c43eeee89d9cefc434091d44575d518e43f6`. This is a new verified arithmetic input to the actual angular selector; it is not a pointwise proof of the target. No Target, Result, graph, route, lockfile, workflows or verifier changes.

## Exact reduction in Lean

Let n=s² be an odd square, p a prime, e≥1, and 2p^e≤n<3p^e. Write N=ordCompl[p](n) for the prime-to-p part of n and G_N=1+X+···+X^(N−1). The **actual signed projection**, omitting all conductors divisible by p, is the integer resultant Res(G_N,D F_n) where D is the exact least common multiple. Its reduction at p is
```
           c^(N−1) G_N(−2)     (c≠0).
```
The proof checks both definitions of the least common multiple, the exact divisor filter, the Frobenius identity for the band-two reduction, and the padding when degree drops under coefficient reduction. If −1 is square modulo p and G_N(−2) is nonsquare, #541's checked selector yields **a rational prime different from p whose exponent in the full actual product is odd**, irrespective of whether p divides the degree. The resulting rational discriminant is nonsquare. There is no odd-exponent assertion about the probe p itself.

## Fifteen reusable probes

If 3 divides the odd square root, the following seven probes work whenever their respective band-two inequalities hold. The prime-to-p square root is still an odd multiple of 3; its square has residue 9 modulo 12, 24, 36, or 72, residue 9 or 33 modulo 48, and residue 9, 81, 225 or 441 modulo 504. Lean checks the exact periods of −2 and the necessary geometric-sum residues at each probe (a divisor of the displayed period would also suffice):

| Probe p | Period | Non-square values |
|---:|---:|---|
| 13 | 36 | 2 |
| 37 | 36 | 23 |
| 97 | 48 | 74, 56 |
| 109 | 36 | 62 |
| 241 | 24 | 171 |
| 433 | 72 | 171 |
| 1009 | 504 | 171, 237, 298, 419 |

The independently checked generic Euler-row interface admits eight further pairs (probe p, required divisor of the odd square root): (41,5), (89,11), (113,7), (137,17), (157,13), (229,19), (277,23), (233,29). The finite verifier compares the half-power of the nonzero numerator with the half-power of the denominator rather than performing field inversion. Divisibility requirements apply to the square root, not the degree only, which is exactly what the Lean API states.

The new family 3^8·13^(2a), a≥0, is always in the second 13-band and has a formally certified nonsquare discriminant; for a≥1 the probe ramifies. The explicit strict-third-quarter member a=5 has degree 904489565021289. The strict-quarter inequalities and actual nonsquare result also kernel-check at 3549²=12595401 (probe 13), 2665²=7102225 (probe 41), and 21357²=456121449 (probe 113), including roots not divisible by 3. The recurrence to infinitely many strict-Q3 members of the fixed 13-family follows in prose from irrational rotation by 2 log₂13 and the strict a=5 interior anchor.

## Independently replayed finite coverage

The interval script uses integer square roots and inclusion-exclusion over active divisibility requirements. All endpoints are exact (strict at both binary quartile ends and half-open for the local band), with four smaller exhaustive controls. For s≤2^32−1 it counts 508,757,495 odd strict-Q3 roots. The seven-probe union certifies 119,887,900, including 3,507,245 with a ramified probe. All fifteen certify **141,195,878** (27.75308067%), including **3,764,148** with a ramified probe. These counts describe this theorem bank, not newly exclusive degrees relative to other PRs, and are not a Lean replay of each integer interval. Finite coverage is not uniform selection or a density theorem.

```sh
lake exe cache get Mathlib.Algebra.Field.GeomSum Mathlib.Tactic
python3 -m unittest discover -s tests
python3 scripts/verify.py
python3 Yamamura/Research/check_band_two_probe_coverage.py
python3 Yamamura/Research/check_band_two_probe_coverage.py --core-only
```

Lean/Mathlib 4.36.0; 8 tests and ordinary project verifier PASS, 7,834 Lake jobs, all added modules and fixed Target kernel-replayed and axiom/import audit passed. The project still reports the target open. The remaining pointwise gap is to find a valid probe or a different witness for each prescribed square outside this bank.

## Lean verification status

All five band-two modules compile under Lean 4.36 and are kernel-checked: `PAdicBandReduction` (cleared truncated log mapping and lcmRange prime-power arithmetic), `BandTwoAngular` (geometric series coefficients and monic degree), `BandTwoMovingProbes` (the signed resultant product reduces to a nonzero even-power scalar times `G_N(−2)`; successful rows produce odd-valuation rational primes distinct from the probe, including ramified probes), `BandTwoProbeTable` (the generic finite Euler-row interface and eight divisor/probe rows), `BandTwoThirteen` (the `3^8 · 13^(2a)` family witness and strict-Q3 anchors). Registered as graph nodes `padic-band-reduction-input`, `band-two-angular-input`, `band-two-moving-probes-input`, `band-two-probe-table-input`, `band-two-thirteen-input`. Exact coverage counting and arbitrary pointwise selection remain unformalized.
