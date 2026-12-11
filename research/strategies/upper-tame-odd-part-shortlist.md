# Degree cutoffs from the odd part of a tame order

Refs [#1 scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7591733484), #53, #70, #312, #572, #582, and #585. Fixed target, result, graph, toolchain, workflows, and verifier unchanged.

## A uniform shortlist in every upper q-power packet

Let q be an odd prime, A≥1 with q∤A, E≥1, n=Aq^E, and write u=(q−1)/2^v₂(q−1). For d∣n with q^E∣d, put B_d=Res(Φ_d, L F_n), where L=lcm(1,…,n). For odd n, scaling by L to the even power φ(d) does not alter a nonidentity conductor's rational squareclass. Consider a prime p≤n, p≠q with odd v_p(B_d) (the norm argument requires B_d≠0). Let e be largest with p^e≤n and b=floor(n/p^e).

In the cyclotomic integer ring at p, the residue of ζ_d has order d' obtained by removing all p-powers from d. The common residue degree is ord_(d')(p), also when p divides A and ramifies. The norm valuation is that degree times the sum of the local integer valuations. Thus an odd valuation needs an odd residue degree and a prime ideal where the reduction of L F_n vanishes. Up to the nonzero scalar L/p^e, that reduction is H_b(ζ_d^(p^e)), with H_b(X)=Σ_(j=1)^b X^j/j. Every root here is nonzero and retains order d'. Therefore ord_(q^E)(p) is odd and at most b−1 (the degree of H_b/X). In particular b≤p−1 and nonidentity upper support cannot come from Band 1.

Write ord_q(p)=h∣u and ord_(q^E)(p)=hq^i, 0≤i<E. Order lifting gives p^h≡1 mod q^(E−i), with p^h≠1 mod q^(E−i+1) when i>0. For each of the φ(h) order-h residues a modulo q, its unique h-torsion lift y modulo q^(E−i) can be computed as a^(q^(E−i−1)) modulo q^(E−i). This follows from lifting the order prime to q, or by LTE applied to a^h. Thus p=y+tq^(E−i) with t≥0, and
```
hq^i+2 ≤ p ≤ A q^E/(hq^i+1)
th < A
h² q^(2i) < A q^E.
```
At i=0 the stronger t(h+1)<A holds. Each layer thus has at most Σ_(h|u) φ(h) ceil(A/h) representatives, before enforcing the sharper h-dependent bounds or primality. This bound depends on u and A, not on q or n at fixed depth. A listed representative is a necessary candidate, not a claimed norm divisor.

For A=1, i<E/2, and there are no h=1 candidates (t=0 and y=1). This recovers the Fermat-prime cutoff of #53. It gives a stronger special rule when u=3: for each admissible i the two primitive cubic lifts modulo M=q^(E−i) add to M−1, and a candidate must be less than M/3. At most one of the two survives per layer. In particular at n=q² there is **at most one** odd-support candidate through n, none at p=q (the leading band there is X), and that candidate must be a primitive cubic lift between q and q²/4. The q lower bound follows from q²∣p²+p+1 for that lift. This is a cutoff statement, not a result on the infinitude of Pierpont primes.

## Exact finite audit: all 280 indicated third-quartile prime squares

Take every q<2^40 with q prime, odd part(q−1)≤511 and 3·2^k/2≤q²<7·2^k/4. All **280** eligible degrees are covered; the largest is 1009317314561² = 1018721441472628622622721. For A=1 and E=2 the shortlist has 648 integer entries, 50 of them prime. For each prime entry test gcd(H_b/X, X^(q²)−1) and remove gcd with X^q−1; in every case the quotient is 1, including the largest exact band b=4024. Since the residue characteristic is not q the root-of-unity polynomial is separable, so this is the exact primitive-order test. The q prime itself cannot divide the cleared upper norm: b=1 at q and roots of unity are units. Therefore **all these actual upper norms have no odd support through the degree**.

For each q other than the two small exceptions, two independent binary character rows are found at good probes in Band 2. The cleared norms are positive, by complex-conjugate pairs of primitive roots. The two signs are
```
(χ_p(Σ_(j=0)^(q−1)(−2)^j), χ_p(Σ_(j=0)^(q−1)(−2)^(qj))).
```
These are the signs of the actual cleared conductor-q and conductor-q² norms: Frobenius permutes the roots, their product is one, and the remaining scalar appears with an even exponent. Every selected sign pair is nonzero, not (+,+), and differs from the other selected row. At q=5 and q=7, exact independent integer resultants replace this probe selection. Thus for all 280 degrees the two norm squareclasses are independent; their product (and the full rational discriminant, since n is a square) is nonsquare. In addition every one has an odd prime strictly above n in the **upper norm**, a consequence of nonsquareness and the low support exclusion. That last prime need not be odd in the full discriminant if the lower packet also contributes at it.

The probe scan is degree-adaptive but finite: it begins at 5n/12 and uses at most 14 tested primes on these instances, with maximum offset 810 from the initial odd integer. This is evidence, not a pointwise asymptotic bound.

## Full-discriminant above-degree refinement on the small subrange

The second checker also bounds lower candidate support by the same calculation with E=1 and degree n=q². It retains all lower modular roots, regardless of their unknown valuation parity. For a set of nonzero Band-2 probes, form the binary fingerprint of each potential low prime using its Legendre symbols. A dual mask annihilating all these fingerprints but not the measured full signature certifies an odd prime above n in the actual discriminant. No factoring of n-scale norms is used. At q=5 the exact product with the small prime part removed provides an independent control.

All 70 eligible degrees with q≤4096 in the same odd-part range pass, up to 3793²=14386849. The checker performed 23,456 candidate lower prime tests. Exact above-degree primes are not located. The five-process exact replay took 3m24s on the cloud computer.

## Reproduction and limits

```sh
python3 Yamamura/Research/check_upper_tame_odd_part.py --emit-lean /tmp/upper-probes.lean
python3 Yamamura/Research/check_prime_square_very_high_cut.py --jobs 5
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

The exact Python 3.12.16 / SymPy 1.14.0 replay checks the compressed support list against 104 brute-force finite-group order controls; 557 independent division-free geometric doublings agree with the quotient computation, and generated Lean residue rows match byte for byte. Positive prime tests are checked by recursive Lucas certificates; negative large prime tests require a directly replayed strong-test failure or a divisor. Packed polynomial convolution has an explicit carry bound and three exact independent Euclidean remainder controls. Lean/Mathlib 4.36 checks layer and lift index bounds, the cubic one-root cutoff, abstract above-degree extraction, correctness of bounded repeated squaring, and all 557 Band-2 residue rows. Ordinary verifier passed 4,196 jobs, both kernel replays, the import/axiom audit, and eight tests (four direct and 2,508 transitive imports for the new module).

The norm-to-harmonic transfer, complete candidate enumeration, and finite discriminant assembly are written proofs and executable arithmetic, not a Lean endpoint. The uniform pointwise goal remains open: seek an above-degree witness that survives the lower packet at an arbitrary hard q, or a different general discriminator. Small odd parts make the upper cutoff cheap, not universally true for all q, and a finite input range does not prove an infinite family.

## Lean verification status

`Yamamura.Research.UpperTameOddPart` compiles under Lean 4.36 and is kernel-checked: the layer order constraints forcing order `h q^i` with `h` dividing the odd part of `q−1`, cubic shortlist uniqueness per layer, repeated squaring, and existence above a cutoff. Registered as graph node `upper-tame-odd-part-input`. The support enumeration and cyclotomic-to-discriminant assembly remain unformalized.
