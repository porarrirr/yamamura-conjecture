# Density-one obstruction to the moving highest-band selector at prime squares

Refs #1 (target, exploration), #202, #398, #401, #407, #440, #444. The new point is that the prime p may depend arbitrarily on the degree. This is an obstruction to a restricted proof strategy, **not** a counterexample to Yamamura. No distribution hypothesis is assumed.

## Statement

Let q be an odd prime, n=q², and let p be any odd prime in a highest leading band, i.e. for some e≥1,
```
(p−1)p^e ≤ q² < p^(e+1).
```
For all but O(X/log²X) of the primes q in [X,2X], **every** such p gives a square discriminant over Q_p. In fact the bound counts even the triples (q,p,e) for which the highest band's leading resultant vanishes. Thus, even restricted to the third dyadic quarter, a relative proportion 1−O(1/log X) of prime roots cannot have a highest-band witness. Here X=2^(k/2) on the k-th dyadic scale.

A uniform variant counts triples with a vanishing leading resultant in any of the top J bands, 1≤J≤X^(1/4)/2, at e≥2 with p≠q: there are O(X^(3/4)/log X + J X/log²X). In particular the leading singular approach across the top o(log X) bands at e≥2 detects at most a density-zero set of prime roots. This variant makes **no assertion** about nonsingular unit signs outside the highest band.

## Proof candidate

1. For a leading band m=floor(q²/p^e)<p, put H_m=Σ_(i=1)^m X^i/i over F_p. If p≠q, the leading resultant of #202 vanishes iff H_m has a zero among the nonidentity q²-th roots of unity. Indeed G_(q²) is separable mod p, and passing from H_m to the actual leading reduction H_m^(p^e) preserves its zeros. A common root has order q or q², and degree f≤m−1≤p−2 because it is nonzero and hence a root of H_m/X. Therefore q | p^f−1. This holds even when only a proper factor is active. Define the integer
```
M_p=∏_(1≤f≤p−2) (p^f−1).
```
Every such q divides M_p and log M_p ≤ (p²/2) log p. Consequently a fixed p contributes at most O(p² log p/log X) distinct q∈[X,2X], with at most one e per q (the leading exponent is unique). Summing over primes p≤Y and using the elementary Chebyshev bound Σ_(p≤Y) log p ≪Y gives O(Y³/log X), simultaneously for **all** bands in this cutoff. In particular choosing Y=X^(1/4) proves the small-prime component. More generally for any Y=o(X^(1/3)) the fraction having a leading singularity at any p≤Y in any band tends to zero. This does not exclude nonsquare unit witnesses at those primes in other bands.

2. For the highest band, e=1 contains no odd squares: the largest odd square strictly below p² is (p−2)², itself below (p−1)p. Also p=q cannot be in the highest band, because e=2 and its leading digit is 1. In the top-J variant restrict to e≥2 and p≠q explicitly.

3. Now count even *all band incidences* with p>X^(1/4) in the top J bands, e≥2. Write u=e+1. The inequalities imply
```
X² ≤ q² < p^u,    (1−J/p)p^u ≤ q² ≤ 4X².
```
Since J/p≤1/2, for sufficiently large X we have 3≤u≤8 and
```
X^(2/u) < p ≤ 8^(1/u) X^(2/u).
```
For each u the elementary prime upper bound gives O(X^(2/u)/log X) possibilities for p. For each fixed p,u the possible prime q lies in
```
[p^(u/2) sqrt(1−J/p), p^(u/2)).
```
Its full length is between (J/2)p^(u/2−1) and J p^(u/2−1), so its logarithm is bounded below by c log X uniformly. Apply the modulus-one case of the [Montgomery–Vaughan interval upper bound](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=12) to bound the number of primes q by O(J X^(1−2/u)/log X), with endpoint padding by one if necessary. The product is O(J X/log²X); sum over the six values of u. Neither prime variable needs an equidistribution estimate.

4. For J=1 and a nonvanishing leading resultant, use #401 (or #440 with T=1). Explicitly H_(p−1) modulo p is c X^((p−1)/2)(X−1)K(X+X⁻¹); the nonidentity q²-th roots come in inverse pairs. The resultant is q² times a nonzero square: paired trace factors give a square and the factors (X−1) multiply to G_(q²)(1)=q². The actual normalized critical resultant is a unit with this square character; the discriminant prefactor q² is square, its sign is positive, and the scaling p^(−e(n−1)) is an even power. Thus the discriminant is locally square. A highest-band witness necessarily lies in the singular triples counted above. For the hard-quarter statement take q in [sqrt(3/2)X,sqrt(7/4)X), whose prime count is asymptotic to (sqrt(7/4)−sqrt(3/2))X/log X by the ordinary prime number theorem.

## Verification boundary and next goal

Finite replay counts highest-band incidences in two independent directions (prime q via exact rounded roots, then prime p via exact square-root endpoints), checks the actual finite-field singular gcd after removing the identity, and uses the composite control from #440. Run `node Yamamura/Research/check_moving_highest_band_density.js`. Hosted V8 checked 1,861 odd prime roots q≤16,000 and found 1,574 highest-band incidences by both enumerations. All 1,493 gcd replays, including all four that survived the order test, were nonsingular after removing the identity; the other 81 are excluded by the order test. The composite control has eight active roots as expected. These are arithmetic controls, not a proof of the asymptotics. Lean 4.36.0 now contains `Yamamura.Research.MovingHighestBandDensity`: kernel-reduced exact highest-band incidence inequalities, composite-control square degree, finite census split `1493+81=1574`, order-candidate comparison, and empty surviving-singular count. The root-order bound, exact interval description, finite-field gcd certificates, Montgomery–Vaughan prime interval upper bound, and asymptotic density argument remain unformalized. Local verification: PASS exact hosted V8 replay (1861 odd prime roots, 1574 highest-band incidences in both enumerations, 1493 gcd replays, 4 order candidates, 0 surviving singular gcds, composite control 8); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). First remaining formal goal: turn the root-order bound and exact interval description into Lean, then import the prime interval upper bound explicitly. The full Yamamura issue remains: choose witnesses outside this vanishing-density selector, or force an odd global norm layer by a different argument.

## Lean verification status

`Yamamura.Research.MovingHighestBandDensity` now compiles under Lean 4.36 and is kernel-checked: exact two-sided highest-band intervals at prime squares 25 and 121 (`inHighestBand`), composite control degree 704106225 = 26535², and finite census arithmetic (1493 gcd replays + 81 order exclusions = 1574 incidences, zero surviving singulars). Registered as graph node `moving-highest-band-input`. Nonidentity root order cutoffs, sieve bounds, and density bridges remain unformalized.
