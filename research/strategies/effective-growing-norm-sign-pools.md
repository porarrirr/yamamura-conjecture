# Effective growing joint sign pools for actual cyclotomic norms

Refs #1 (target/exploration), #202/#283 (factorwise band reduction), #269 (joint signs across different degrees), #284/#290 (fixed or GRH-budgeted factor rank), #331/#332/#334 (other uses of AP counts). The result below treats **one actual square degree, several moving conductor blocks, and every ordered sign vector at a single prime**. It is unconditional, but under a small-conductor hypothesis.

## Joint sign theorem

Let n=s² be odd, and choose independent positive auxiliary squareclasses E_1,...,E_k, where each E_i is a product of Phi_(2d)(2) over the chosen actual norm block of conductors d>1 dividing n. Let Q be the lcm of the conductors of their primitive quadratic characters, and W the product of all auxiliary factors used (repetition allowed). The following assertion holds with some absolute effectively computable δ>0 and for sufficiently large n, effectively:

If Q<=n^δ, then in the exponent-one band (n/3,n/2) any specified sign vector has weighted prime mass
`>> n / (2^k sqrt Q)`.
To remove all singular primes p|W, it suffices that log W=o(n/(2^k sqrt Q)), or that it is below a sufficiently small absolute constant times this bound. In particular if log W <= (δ/2)log n then every vector occurs nonsingularly, since Q<=4W and no prime of W is in the interval. A positive mass yields an actual prime for that vector; it is not a witness for an arbitrary unselected factor.

**Proof.** On the group G=(Z/Q)^*, independence means the homomorphism into {±1}^k is surjective: otherwise a nonempty product of its characters is trivial, equivalent to the corresponding rational product being square. Each fiber contains phi(Q)/2^k reduced classes. Apply [Thorner–Zaman, Theorem 1.1 and (1.2), (1.7)–(1.8)](https://arxiv.org/pdf/2108.10878) to x=n/2, h=n/6. The effective bound on a possible exceptional zero yields lambda(a)>>Q^(-1/2) uniformly in a for x large; if no such zero exists, lambda(a)=1. Choose δ less than 1/24 and small enough in terms of their effective error constants. Then lambda h/phi(Q)>>n^(1-3δ/2) exceeds x^(32/37+1/100), and the factor exp(-c log x/[log Q + O((log x)^(2/5)(loglog x)^(1/5))]) times the effective implied constant is less than 1/2. Thus each class contributes at least lambda h/(2 phi(Q)) weighted by log p. The upper endpoint n/2 is nonintegral, so the open interval in the band is exactly the prime interval tested. Summing over the fiber yields the claimed bound. Removed primes have total log weight at most log W.

There is a sharper description of the exceptional term. If the exceptional character is not in the span of the selected characters, it has mean zero on every sign fiber: it is nontrivial on their common kernel. The mean lambda is then 1, so the lower weighted bound is >>n/2^k. If it is in their span, its sign is determined by the requested vector, and the same stronger bound holds when that sign is negative. The weaker bound above covers all possibilities without assuming a zero-free exceptional case.

Finally for a nonsingular p, reduction p F_n=H_2(X)^p, H_2=X(1+X/2), yields actual factorwise unit sign (Phi_(2d)(2)/p), since the scalar 2^(-phi(d)) is a square, Frobenius permutes roots, and the removed p-exponent is even. This gives the claimed sign vectors on actual norms. If the selected signs form a proper subproduct, none of this fixes the complementary sign.

## A genuinely growing unconditional rank corollary

Take prime-power factors from #284, optionally with eligible mixed factors from #290. For a prime-power collection of totient budget T, the elementary height bound is log W<T log 2. Consequently a sufficiently small absolute multiple of log n in place of T is enough to realize all signs, for all sufficiently large n. This differs from the previous unconditional fixed-pool implication; for example with 3^j dividing n for every j<=k it permits a growing k up to log_3(log n)+O(1), since sum_{j<=k} phi(3^j)=3^k-1. The GRH larger sqrt(n) budget is separate and is not used here.

## Exact hard-quarter census

Take n=893025=945², and the nine actual conductors
`3,5,7,9,25,27,49,81,6615`.
This degree lies in the hard quarter and all nine conductors divide it. All 512 ordered sign patterns occur at nonsingular exponent-one Band-2 primes. The 11,632 primes in the band contain zero singular cases; each pattern occurs between 9 and 41 times, with the last new pattern at p=341617. For each pattern the replayer independently verifies one representative by constructing the integral cyclotomic polynomial and evaluating its modular Euclidean resultant against H_2, a total of 4,608 comparisons.

As a negative control, at hard n=99225 the same nine actual factors are independent (#290), yet only 486 of the 512 joint signs appear among all 1,549 Band-2 primes. Full rank alone does not imply every sign at one prime in the available interval. Neither numerical degree is claimed to be beyond known finite coverage.

`node Yamamura/Research/check_growing_joint_norm_signs.js`: exact hosted V8 passed both censuses and 4,608 independent polynomial resultant checks. Lean 4.36.0 now contains `Yamamura.Research.GrowingJointNormSigns`: kernel-reduced exact hard-degree, dyadic-quarter, conductor-divisibility, pattern-count `2^9=512`, positive census arithmetic, and negative-control comparison. The finite character-fiber count, exceptional-character averaging, cyclotomic resultant construction, effective AP estimate, and sign independence proof remain unformalized. Local verification: PASS exact hosted V8 censuses and 4608 independent polynomial resultant checks; PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). First remaining formal goal: the finite character-fiber count and exceptional-character averaging; then formalize the imported effective AP estimate or keep it an explicit dependency. Pointwise full-discriminant witness selection for unrestricted conductors and exclusion of complementary cancellation remain unresolved. No Target/Result/graph/route changes.

## Lean character fiber input

`Yamamura.Research.CharacterFiberInput` kernel-checks the first formal goal inputs: the character fiber decomposition (total cardinal = sum of fiber cardinals), fiber disjointness, the exact sign-pattern census count `2^9 = 512`, and exceptional averaging (if the total is below `t.card·B` some fiber is below `B`). Registered as graph node `character-fiber-input`. The Thorner–Zaman effective AP bound as explicit dependency, exceptional-character bias quantification, and singular-prime loss remain unformalized.
