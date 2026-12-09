# Full squareclass rank for low prime-power cyclotomic blocks

Refs #1 (target/exploration), #150/#161/#164 (auxiliary private squareclasses), #202 (normalized band bridge), #260/#267 (matrix and cut criteria), #273/#274/#276/#283 (smoothed GRH bound and low actual block products). The new point is to handle **every** nonempty subset of a budgeted prime-power block, including even-cardinality subsets and higher powers, not just unions with an odd number of squarefree indices.

## Unconditional auxiliary rank

For odd prime q and a>=1 let E(q,a)=Phi_(2q^a)(2)=(2^(q^a)+1)/(2^(q^(a-1))+1). The entire collection of these rational squareclasses is independent.

1. If p is an odd prime divisor of E(q,a) and p!=q, the root-order criterion for cyclotomic polynomials in characteristic p gives ord_p(2)=2q^a, so p cannot divide another such seed except as a nonprimitive prime there. The only possible nonprimitive prime is q=3: modulo q the numerator and denominator before division are both 3 by Fermat (or repeated Frobenius). At q=3, LTE gives v_3(E(3,a))=1 for every a. Further, 3 cannot be primitive at any of these indices since ord_3(2)=2. Thus all seeds with the 3-factors removed have pairwise coprime supports.
2. For q>3 and a=1, E=(2^q+1)/3≡3 mod8, hence is nonsquare. At q=3,a>=2, numerator and denominator in E are both 1 mod8, so E/3≡3 mod8 and E/3 is nonsquare. E(3,1)=3 independently supplies the 3-coordinate.
3. For q>3, a>=2, let x=2^(q^(a-1)) and d=(q-1)/2. Write c_j=(-1)^j binom(2j,j)/4^j. The integer I=sum_{j=0}^{d-1} c_j x^(d-j) is integral term by term: k=v_2(x)=q^(a-1)>=2(d-1), and k(d-j)>=2j for j<d. The alternating binomial series gives
   sqrt(E) = x^d(1+1/x)^(-1/2) sqrt(1+x^(-q))
           = I+c_d+epsilon.
   The first omitted term in x^d(1+1/x)^(-1/2) has magnitude |c_(d+1)|/x < |c_d|/x, and bounds the alternating tail. The second square root changes the value by at most x^(d-q)/2=1/(2x^(d+1)), at most |c_d|/(2x) because x>=4 and |c_d|>=4^(-d). Thus |epsilon|<3|c_d|/(2x)<|c_d|<=1/2. The distance from I+c_d to the closest integer is |c_d|, proving nonsquareness. No general Nagell–Ljunggren assertion is required.

In any nonempty product, a chosen seed other than E(3,1) has a private odd valuation outside 3. If E(3,1) is the only factor it is also nonsquare. Moreover E(q,a)<2^phi(q^a) by the exact quotient formula.

## Transfer to actual norm factors

Let n=s² with s odd, and S a finite set of distinct odd prime powers dividing n. Put T=sum_{d in S} phi(d); set R_d(n)=Res(Phi_d,F_n)>0. Under RH and real primitive Dirichlet GRH, for every fixed c with
`0<c<0.1296455207.../log(2)`,
for all sufficiently large odd s, **uniformly in S with T<=cs**, the squareclasses of R_d(n), d in S, are independent.

For any nonempty subset U of S put B=product_{q^a in U} E(q,a). It is nonsquare by the unconditional rank. Its positive squarefree kernel yields a nontrivial even quadratic character of conductor Q≤4B, with log B<T log 2. The smooth exponent-one Band-2 witness criterion of #283/#274 therefore supplies a prime p in (s²/3,s²/2) not dividing B with character -1. Only its asymptotic version is needed: for log B=O(s), the threshold in step 3 of #283 is log Q + O(1) + O((log s)^2/s^(1/3)) < 0.1296455207... s. The O(1) also absorbs the fixed archimedean integral; no particular numerical upper bound for it is needed. The higher-prime-power error follows by bounding each of O(log s) lengths by s^(2/3) and the weight by O(log s/s). The fixed positive margin between c log 2 and the limiting constant eventually dominates all these errors. This invokes the actual smooth criterion, not #258 as a merged or independently verified GRH endpoint.

The Band-2 normalized norm of R_d modulo p is 2^(-phi(d)) E(q,a) for d=q^a: reduce pF_n to X^p+X^(2p)/2, then take the norm at primitive d-th roots. Since p>s and p∤d, Frobenius just permutes the roots. The p-scaling and 2-scalar are squares (phi(d) even). Therefore the product of the actual R_d over U is nonsquare in Q_p, for *every* nonempty U. This proves rank |S|. For a fixed set S the same conclusion holds **unconditionally** for all sufficiently large s with S|s² elementwise, by the prime number theorem in arithmetic progressions for the finitely many fixed nontrivial characters and their bad primes. The theorem does not say the product over all d dividing n is nonsquare, unless S already covers all those d.

For instance at n=3^(2b), S={3,9,...,3^(b-2)} has T=3^(b-2)-1<s/9 and under GRH yields rank at least b-2 for all sufficiently large b. Infinitely many live in the hard dyadic quarter by irrational rotation of 2b log_2(3).

## What the rank forces under a hypothetical square

If the full discriminant were square, then for **each** nonempty U⊆S some prime must give odd aggregate valuation to both U and its entire complement. Indeed all actual factors are positive, so nonsquareness of a product forces odd valuation at some finite prime; full even valuation puts odd parity on the complement. In particular, no nonempty subset of S can be a union of connected components in the projected graph defined by shared odd valuations. The valuation rows restricted to S must span F_2^S. If the rows from primes with no odd support outside S span dimension r, then at least |S|-r distinct primes have a nonzero row on S and an odd valuation in at least one outside factor. This last statement is about support, not odd aggregate parity on both sides of the *fixed* cut S. The argument does not bound r or exclude the necessary crossing primes.

## Unconditional rank-eight actual control

For n=99225=315² in the hard quarter, take S=(3,5,7,9,25,27,49,81). Computing the normalized actual polynomial resultants gives eight independent sign rows over F_2 at primes 33083, 33091, 33107, 33113, 33149, 33151, 33179, 33181. This proves all 255 nonempty products of these actual factors are nonsquares, without GRH or a prime cutoff assumption. These eight factors are not all d|n; this is not a new finite degree coverage claim.

`node Yamamura/Research/check_low_cyclotomic_prime_power_rank.js`: exact hosted V8 replay passed 58 private nonsquare seed checks, 1,653 pairwise gcds and 80 direct polynomial resultant checks, with rank eight. Lean 4.36.0 now contains `Yamamura.Research.LowCyclotomicPrimePowerRank`: kernel-reduced exact hard-control scale data, selected-conductor divisibility, rank/product counts, independent sign-row prime ordering, and replay dimensions. The dyadic binomial truncation gap, private-support lemma, normalized resultant matrix certification, and analytic transfer remain unformalized. Local verification: PASS exact V8 replay (58 private nonsquare seeds, 1,653 pairwise gcds, 80 direct polynomial resultant checks, rank eight); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). The exact cyclotomic-order input behind private support is kernel-checked in `Yamamura.Research.BandTwoCyclotomicOrder`. First remaining formal goal: the finite binomial truncation gap and the full private-support lemma, then the normalized resultant bridge and analytic criterion. Next `lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py`. Remaining pointwise obstruction: rule out high-conductor cancellation under the exact support conditions or select a witness for the full product. No Target/Result/graph/route changes.
