# A below-radical cyclotomic square-root gap and mixed actual norm rank

Refs #1 (target/exploration), #141 (dyadic square-root gap for k>=r), #150/#161/#164 (private seeds), #202 (band bridge), #283/#284 (analytic low-block test and prime-power rank). The new analytic estimate replaces the radical threshold by a bound in the totient plus a square-root term. Neither it nor the rank statement settles pointwise nonsquareness of the full discriminant.

## A uniform partition-product bound

Let r>1 be odd and squarefree, h=phi(r)/2, P=Phi_(2r), and f(z)=sqrt(P(z)) with f(0)=1. Put b=2h-s_2(h), where s_2 counts binary ones. We prove P(2^k) is nonsquare if
`k >= b+2+3 ceil(sqrt(h+1))`.
This criterion may be combined with #141's k>=r rather than replacing it on small r.

Recall the exact denominator argument of #141: P(0)=1 and its linear coefficient is odd by the squarefree cyclotomic product. In the formal binomial expansion of f, its z^j coefficient has 2-adic valuation -j-v_2(j!) since the binomial term of index j contributes a uniquely lowest valuation, with only odd leading factors. Thus for even X, the reciprocal truncation S(X)=sum_{j=0}^h [z^j]f(z) X^(h-j) has exact denominator 2^b and distance at least 2^(-b) from the nearest integer. The remaining task is a sharp uniform error bound.

For t>0 and |z|=rho=e^(-t), every factor (1+z^m)^(mu(r/m)/2) has absolute value at most (1-rho^m)^(-1/2); this uses (1+a)(1-a)<=1 for positive exponents. Extending the product from divisors of r to all m>=1 gives
```
log max_|z|=rho |f(z)| <= (1/2) sum_(j>=1) 1/[j(exp(tj)-1)] < 1/t.
```
The identity is the absolutely convergent logarithm of the Euler partition product; the inequality follows from exp(tj)-1>=tj and sum j^(-2)<2. By Cauchy's estimate and reciprocity, the error at X=2^k is less than
`exp(1/t+t(h+1)) / [X(1-e^t/X)]`.
Take t=(h+1)^(-1/2). As X>=2 exp(t), the error is less than 2 exp(2 sqrt(h+1))/X, which is less than 2^(1+3 ceil(sqrt(h+1))-k) since 2/log(2)<3. Under the stated bound this is below 2^(-b). In particular the sufficient exponent is phi(r)+O(sqrt(phi(r))) instead of r; for r=105, h=24, b=46 and the sufficient bound is exactly 63<105.

## Mixed private support and transfer

For an odd index D>1 write r=rad(D), k=D/r; the prime-power substitution gives Phi_(2D)(2)=P(2^k). If a rational prime A divides this seed, either ord_A(2)=2D or 2D=ord_A(2)*A^j for j>=1, in which case its valuation is 1 by LTE. In the second case A must be the largest prime factor p of D, because ord_p(2)|(p-1) cannot contain a larger prime. Thus if 2D/p^v_p(D) does not divide p-1, every prime divisor is primitive. The simpler sufficient inequality 2D/p^v_p(D)>p-1 is convenient for the replay.

If the bound proves the seed nonsquare and the nonprimitive prime does occur with p not 1 mod8, the seed divided by p is still nonsquare because X=2^k is divisible by 8 and the seed is 1 mod8. So this gives a private odd valuation in either case (no claim when p=1 mod8 and the nonprimitive prime actually occurs). Primitive supports are disjoint by order and cannot masquerade as nonprimitive factors in other seeds **of this eligible collection**, except possibly as their largest primes. To see independence even when such nonprimitive factors are allowed, order the indices by increasing value: if A is nonprimitive at index D', its primitive index D=ord_A(2)/2 is strictly smaller than D'. Select the largest chosen D in a putative relation. Its private primitive odd valuation cannot occur at any smaller chosen index, so it cannot cancel. The same argument includes the prime-power seeds of #284, using the prime 3 explicitly for D=3, where it can only recur at powers of 3 already larger. This is triangular independence rather than a claim of unconditional pairwise coprimality.

Infinitely many indices fall strictly below #141's exponent threshold: take primes p>7 with p=5 mod8, r=15p, k=9p, and D=135p². For sufficiently large p the sufficient bound is at most 8(p-1)+O(sqrt(p))<9p<15p. If p were nonprimitive its order would be 270, but p=5 mod8 gives nonsquare 2 and full order 2-part 4, whereas 270 has 2-part 2. Dirichlet's theorem gives infinitely many such p.

For n=s² and a selected set of these D dividing n (optionally with prime powers), each nonempty auxiliary product B is nonsquare by this independence. The exact height bound log Phi_(2D)(2)<=phi(D)log 2+2^(-k)/(1-2^(-2k)) follows by bounding the logarithmic product over odd divisors. If the sum of the selected log seed values is <=c*s with a fixed c<0.1296455207..., the smoothed RH + real Dirichlet GRH criterion of #283/#274 gives nonsingular Band-2 witnesses separately for all nonempty products for sufficiently large s, exactly as #284. This gives actual rank including these mixed indices. For a fixed finite set of D the transfer is unconditional for sufficiently large odd s with all D|s² by PNT in arithmetic progressions. No conclusion about the higher-conductor complement follows from rank alone.

## Exact hard-quarter rank nine

At n=99225=315², D=6615 divides n and has (r,k)=(105,63), so it is genuinely below the #141 threshold. Its largest prime is 7 and 2D/49=270>6. Adding this D to the eight actual indices of #284 gives rank nine (511 nonempty products). The replay tests the actual normalized norm by forming Phi_D through a truncated integral product, evaluating its resultant with X+X²/2 by modular Euclid, and comparing to the separately computed integer seed. The reduction is valid because pF_n=(X+X²/2)^p mod p in the exponent-one band, and Frobenius preserves the base-field norm. The nine pivots are 33083, 33091, 33107, 33113, 33119, 33149, 33151, 33179, 33181. This is direct finite-field certification, not GRH and not a new finite coverage record for the conjecture.

`node Yamamura/Research/check_mixed_low_cyclotomic_rank.js`: hosted V8 passed 36 exact square-root gaps at odd mixed D<=7000 satisfying the stated strong nonprimitive exclusion, 36 gcds against accumulated preceding seeds, and 90 independent modular resultants for the actual matrix. One checked index is below the radical threshold. Node CLI, Lean 4.36, cache, repository tests and verifier not run. First formal obligation: the positive partition-product/Cauchy error bound given #141's exact dyadic coefficients; then primitive-support triangularity and #202/#284 transfer. Remaining pointwise obligation: exclude cancellation in the complementary actual factors or select a local witness for the full discriminant. No Target/Result/graph/route changes.
