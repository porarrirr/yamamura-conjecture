# Exact prime density for the fourth-band offset n=5p-4

Refs #1 (target/exploration), #104 (fourth-band cubic Frobenius and singular norms), #202 (actual discriminant bridge), #281 (a different fourth-band exponent), #349 (third-band split/nonsplit offsets). This proves a density for a single fixed linear relation between degree and prime. It does not count prime values of a quadratic in the square root of the degree.

For a rational prime p≡1 mod8, let n=5p-4. Outside the finite ramification set of the cubic, the primes at which p witnesses nonsquareness of this actual discriminant have natural density **5/48 among all rational primes** (equivalently 5/12 within the progression). Separately, the contribution is 1/16 from the linear-plus-quadratic splitting type and 1/24 from the irreducible cubic type. Fully split primes never witness at this offset.

## From the discriminant to a twisted norm

Let U=(3X³+4X²+6X+12)/3 and alpha_i be its three roots. Because n is in band four, the p-normalization reduces p F_n to (XU/4)^p. Removing X and the even-degree scalar leaves the character of Res(U,G_n), with G_n=(1-X^n)/(1-X). The discriminant sign is positive (n≡1 mod8), the removed p-valuation is even in the nonsingular case, and n≡-4 is a square modulo p. Thus the character is the actual discriminant unit character even when n is not a square. A zero residual norm is not counted by this argument. Below we show it can occur at only finitely many primes for this offset.

For a prime of the splitting field with Frobenius σ, exponent n=5p-4 gives the twisted product
```
C_σ = product_i (alpha_i^4 - σ(alpha_i)^5)
      / [product_i alpha_i^4 (1-alpha_i)].
```
Its reduction is precisely Res(U,G_n): multiply each numerator and denominator of G_n(alpha_i) by alpha_i^4. The denominator is nonzero over Q and at good primes. Conjugating σ conjugates its product; it belongs to the fixed field of the centralizer of σ. For identity Frobenius each quotient is 1, so C_id=1.

The integral cubic is irreducible modulo 13, and its discriminant is -24528=-16*1533. Its splitting field K has group S3 and quadratic subfield Q(sqrt(-1533)). We use the prime-ideal version of the [Chebotarev density theorem](https://www.jmilne.org/math/CourseNotes/ANT301.pdf#page=148); for fixed fields the degree>1 prime ideals contribute O(sqrt(x)) up to norm x and do not affect rational prime densities.

## Transposition: 1/16 of all rational primes

For a fixed root a, write the monic quadratic cofactor as X²+uX+v, D=u²-4v. Let T_j be its power sum with T_0=2, T_1=-u and T_j=-uT_(j-1)-vT_(j-2). For the transposition of the two other roots, the linear factor's G_n value is 1, and
`C_τ = B(a) = [v^4(1+v)-T_9] / [v^4(1+u+v)]`.
This also defines B(a) when we evaluate it at a split prime, with the artificial transposition rather than the actual Frobenius. In Q(a,zeta_8), D and B(a) are independent squareclasses: at p=137,a=34 the residues (D,B)=(58,39) have signs (-,+), and at p=257,a=95 the residues (193,96) have signs (+,-). Both simple linear roots and primitive eighth roots lift to Q_p, so these reductions test squares in the characteristic-zero field. Thus the biquadratic extension gives one quarter of prime ideals with both signs negative. After omitting higher degree ideals, each favorable rational prime contributes exactly four ideals (the unique linear root and the four choices of the eighth root), yielding density 1/16. Nonzero values in the controls ensure only finitely many ramified or zero-residue exclusions.

## Three-cycle: 1/24 of all rational primes

Fix one 3-cycle σ. Its centralizer is A3, so C_σ lies in Q(sqrt(-1533)). Put E=Q(sqrt(-1533),zeta_8). The degree is eight: the quadratic discriminant field is none of the three quadratic subfields of Q(zeta_8). The compositum KE/E is cyclic cubic. At p=41, the cubic is irreducible modulo p, p≡1 mod8, and the direct cubic determinant gives 34, a nonzero nonsquare. Here p splits in E since the discriminant is square at p. An orientation can be chosen so that the prime has Frobenius σ, making this an exact test that C_σ is nonsquare in E. Hence KE(sqrt(C_σ))/E has group C3×C2. Exactly 1/6 of the prime ideals have the specific oriented Frobenius σ and negative quadratic sign. Each favorable rational prime contributes four such degree-one ideals: for its eight ideals of E, the two possible discriminant-field orientations interchange σ and σ^(-1), with four choices of eighth root for either orientation. The twisted product depends only on that orientation; among the four with the matching σ its sign equals the actual norm sign. This yields density 1/24. Nonzero C_σ and its conjugate have only finitely many zero-residue primes.

## Replay and limitation

The exact hosted V8 replay compares the Frobenius quotient determinant with independent geometric doubling in 401 prime/degree pairs; it also verifies the transposition trace formula at all linear roots in its sampled nonsplit cases. The hard squares 441=5*89-4 and 1681=5*337-4 have residues 33 and 116, from the three-cycle and transposition branches respectively. These are not new finite degree records. For an arbitrary square s², this offset is available only if p=(s²+4)/5 is prime; Chebotarev does not assert that, much less that its sign is negative after that restriction.

Replay `node Yamamura/Research/check_fourth_band_offset_four_density.js`. Lean 4.36.0 now contains `Yamamura.Research.FourthBandOffsetFour`: kernel-reduced exact cubic-discriminant factorization, density numerator decomposition `3+2=5` in forty-eighths, hard-square offset arithmetic, and Euler nonresidue certificates for the hard residues and field-independence controls. The twisted norm, transposition trace identity, finite-field Frobenius computation, Chebotarev dependency, and rational-prime orientation counts remain unformalized. Local verification: PASS hosted V8 replay (401 prime/degree pairs, exact hard seeds); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). First remaining formal goal: twisted norm and transposition trace identity, then the Chebotarev dependency and rational-prime orientation counts. No Target/Result/graph/route changes.

## Lean twisted norm input

`Yamamura.Research.TwistedNormInput` kernel-checks the first formal goal inputs: the order-three Frobenius-twisted norm `x·σx·σ²x` and trace `x+σx+σ²x`, norm multiplicativity, trace additivity, twist invariance of the norm along an order-three cycle (`σ³ = id`), and the fixed-point collapse `N(x) = x³`. Registered as graph node `twisted-norm-input`. The Frobenius-twisted cubic discriminant-unit computation, independent sign controls, oriented Chebotarev count (5/48 density as explicit dependency) remain unformalized.
