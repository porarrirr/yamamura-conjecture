# Compact two-pool Band-2 certificates for a large hard-square frontier

Refs #1 (exploration), #202 and #392 (actual discriminant bridge), #220 (dual-band finite frontier through odd root 44,000,001), #399 (kernel-checked finite frontier; no claim to extend that *formal* frontier), and #448 (single-degree batch selector). This is finite coverage of the hard quarter only. It is not a density statement, moving-prime existence theorem, or a solution of the remaining degrees.

## Finite statement and exact reduction

For every odd integer s≥44,000,003 up to **2,840,853,837**, **provided** n=s² is in the third dyadic quarter of one of the listed scales, there are two distinct primes p with
```
2 p^4 ≤ n < 3 p^4,   ((2^n+1)/3 | p) = −1.
```
The primes lie in disjoint certified pools at each scale. For a scale k, the interval is [3·2^(k−1),7·2^(k−2)). The first allowed odd root is the smallest odd integer above floor(sqrt(3·2^(k−1)−1)), cut at 44,000,003. The last is the largest odd integer at most floor(sqrt(7·2^(k−2)−1)). Thus the omitted degrees in between successive scales are precisely outside the hard quarter; the result does not cover them.

For p≥5 and 2p^4≤n<3p^4, the reduction of p⁴F_n is (X+X²/2)^(p^4). By multiplicativity of the resultant and Frobenius over F_p, the reduced normalized critical product has the sign of G_n(−2)=(2^n+1)/3, since X and the nonzero leading factor contribute squares. The sign in the rational discriminant is positive, n is a rational square, and normalization multiplies by the square p^(4(n−1)). This does not need p∤s, since the resultant calculation is valid on the finite quotient by the monic derivative even in the ramified case, and the factor n is removed over Q before reduction. A negative nonzero character therefore proves actual rational discriminant nonsquareness. Zero is never used as a witness.

## The certificate is a list of primes, not a list of degrees

For odd roots s in a block [L,H], a prime eligible for every degree is chosen from the exact integer window
```
floor((H²/3)^(1/4))+1 ≤ p ≤ floor((L²/2)^(1/4)).
```
The lower endpoint is strict in p⁴ and the upper is inclusive. An eligible prime has a periodic sign row on s modulo p−1 by Fermat's theorem. On an odd-root index i=(s−1)/2 its period is (p−1)/2. The generator uses two disjoint subsets of eligible primes (alternate indices in prime order), ranks rows by the fraction of negative odd residues, and removes already covered roots in blocks. It records only a prefix of each pool; its output is small regardless of the number of degrees it checks. The submitted JSON is an explicit finite coverage certificate: 13 blocks, 26 pools, 613 prime entries, and exactly 354,319,014 covered odd roots. Two disjoint exponent-four pools remove the misses seen in the tighter pilot exponent-five windows.

The independent checker does not regenerate the pools or use the generator's quadratic-residue table. It checks primality by division; verifies bands and exact endpoints via BigInt; computes Euler's criterion for every periodic row; then scans each odd root to check both pools. In addition it uses direct full-exponent BigInt modular powering on three roots per pool per scale. All modular multiplication on the fast Number path is exact, since its integer products are below 60000²<2^53; integer roots and band inequalities use BigInt exclusively.

## Reproduction and limits

```sh
node Yamamura/Research/generate_periodic_band_two_cover.js
node Yamamura/Research/check_periodic_band_two_cover.js
```

The generator saves no expanded witness table; it prints the explicit prime pools. The checker accepts the adjacent JSON. Hosted V8 generation and the independent 102.323-second replay were executed at the entire stated scope, with 78 independent full-exponent BigInt controls. Lean 4.36.0 now contains `Yamamura.Research.PeriodicBandTwoHardCover`: kernel-reduced exact endpoint hard-quarter scales, compact-certificate dimensions, block endpoint data, and replay dimensions. The odd-root period theorem, per-prime Euler rows, chunked finite cover, primality certificates, disjoint-pool verification, and normalized discriminant bridge remain unformalized. Local verification: PASS independent hosted V8 checker (13 hard scales, 354,319,014 odd square roots, 613 prime cells, 78 direct full-exponent controls); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). First remaining Lean obligation: formalize the odd-root row period and verify one compact block with chunked `decide +kernel`, using the existing #399/#392 discriminant bridge and independent primality certificates. These are arithmetic coverage certificates, not folded into the proof graph or final theorem. The central open question remains how to choose a witness for a prescribed degree beyond these finite intervals.

## Lean verification status

`Yamamura.Research.PeriodicBandTwoHardCover` now compiles under Lean 4.36 and is kernel-checked: exact endpoint hard scales at both ends of the cover, compact certificate dimensions (13 blocks, 26 pools, 613 primes, 354319014 roots), and first-block endpoints. Registered as graph node `periodic-band-two-cover-input`. Odd-root period, chunked cover checker, and the normalized discriminant bridge remain unformalized.
