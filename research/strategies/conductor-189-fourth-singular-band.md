# A whole second-digit window at the 71,821 prime

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7575376366)), #504 and the separate leading-12 family. Exploration only. #504 checks the exact lower-prime derivative mask and depth at one seed, n₀=466948881=3^4·7^8. The two additions here are stabilizing the **complete** mask along the fixed 3-exponent tower and eliminating **every** deeper second-digit exception at p=71821.

## The full mask sticks when only the 7-exponent grows

Let n=3^4·7^b with b≥8, e=floor(log_p n)≥1, and suppose floor(n/p^e)=6501. Then p^e F_n reduces to (X H_6501(X))^(p^e) modulo p, where H_m=Σ_(j=1)^m X^(j−1)/j. Since p∤n, G_n=(X^n−1)/(X−1) is separable. Any root of H_6501 has extension degree f≤6500. If such a root is a root of unity with order supported on {3,7}, its 7-part has exponent at most
```
v_7(p^f−1) = v_7(p−1)+v_7(f) ≤ 1+4 = 5.
```
This is LTE, since p≡1 mod 7. The 3-primary exponent allowed by n is always exactly four. Therefore the set of nonidentity stationary points is identical to that for n₀, and can also be computed from X^(3^4·7^5)−1. Exact gcd in both cases gives the single linear factor X−54997; z=54997 has exact order 189. The assertion includes all nonsplit extension roots, not just the linear factors of H_6501.

The independent Node replay uses carry-free integer packing for polynomial convolution and a checked reverse-series reciprocal for fast remainders. It checks every high coefficient of each division; Euclid then returns the entire gcd. It does not reuse #504's Python/FLINT remainder or resultant.

## Each of the 71,821 second digits gives valuation one

As in the leading-12 computation, write floor(n/p^(e−1))=6501p+d. At the order-189 Teichmüller representative z (p≡1 mod 189), only the top two reciprocal layers contribute modulo p² in A=p^e F_n. With S_d=Σ_(j=1)^d z^j/j in F_p, the first digit after the common zero is
```
A(z)/p = 40005 + 6325 S_d + [e=1]    (mod p).
```
The constant p^e is responsible for the difference at e=1. In particular the seed d=40560 returns 39770, matching #504. **Neither expression ever vanishes** in 0≤d<p. An exhaustive forward reciprocal recurrence and a separate blocked batch-inverse scan both check the full interval. Thus v_p(Res(G_n,A))=1, as all other G_n roots give units, and v_p(disc(F_n))=1−e(n−1) is odd.

## Infinitely many strict-Q3 squares, with an explicit prefix count

Apply this to n_k=466948881·49^k. A simultaneous return of the two phase coordinates k(log₂49,log_p49) to within 1/128 and 1/180000 modulo 1 retains the seed's strict third-quarter and leading p-digit windows. For base b and grid size M the normalized variation is bounded by n₀ log(b)/(M−log(b)); log 2<7/10 and log p<12 suffice for both checked margins. Among N+1 orbit points with 0≤k≤N, one cell of this rectangular grid contains at least ceil((N+1)/23040000) points. Subtracting the earliest index gives that many distinct returns in the prefix. This uses no logarithm-independence assumption.

An exact nonseed example is k=1426650 (e=496540), verified by integer power comparisons. No claim is made that this is the first positive return. The result is one explicit singular-prime family, not a pointwise proof for every strict-Q3 degree or an above-degree witness.

Replay `node Yamamura/Research/check_189_fourth_singular_band.js`. Lean 4.36.0 now compiles `Yamamura.Research.FourthSingularBand189` with no `sorry`: kernel-checked stationary-mask congruences, representative nonzero second digits, strict-Q3 seed arithmetic, and exact replay dimensions. LTE exponent saturation, degree-6500 Euclidean masks, inverse recurrence controls, strict-Q3 recurrence transport, and the discriminant bridge remain unformalized. PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (18,254 build jobs; kernel replays of `Yamamura.Research.FourthSingularBand189` and `Yamamura.Target`; import/axiom audit clean). First formal goals are the LTE transfer at an arbitrary factor of the leading polynomial and the two-layer reciprocal identity. The existing target/result/graph/verification files are unchanged.

## Lean verification status

`Yamamura.Research.FourthSingularBand189` compiles under Lean 4.36 and is kernel-checked: stationary mask arithmetic at prime `71821`, the representative second digits never vanishing for either exponent case, strict-Q3 seed dimensions for `466948881 · 49^k`, and replay dimension arithmetic. Registered as graph node `fourth-singular-band-input`. The LTE exponent bound, exact degree-6500 Euclid computation, and pointwise selection remain unformalized.
