# Pointwise barriers to second-band conductor compression

Refs #1 (target/exploration), #151, #178, #182, #202, #209, #213, #220, #222, #223, #228, #252, #258 and #259. Scope: https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7542528426. Primary role: refutation research. No changes to Target, Result, proof graph, active route, or verifier. This is not a proof or refutation of Yamamura's conjecture.

## 1. Exact all-exponent conductor countermodel (elementary)

For any integer n>=9, let S(n) be the primes p>=5 such that 2p^e<=n<3p^e for some integer e>=1, and let M=3 product_{p in S(n)} p. Put A=1+2M^2 and d=sf(A), the positive squarefree kernel. Then:

* d>1, d=19 mod 24, and every prime factor of d is 1 or 3 mod 8.
* (d/p)=+1 for every p in S(n), simultaneously, with no singular primes.
* The real quadratic discriminant Delta=4d satisfies log Delta <= n/3+o(n) as n tends to infinity, and the explicit elementary inequality Delta<2^n holds for every n>=10^6.

Proof. M is odd and divisible by 3; A=19 mod 24. Removing an odd square prime to 3 preserves this residue (every unit square modulo 24 is 1). In particular A is nonsquare. For p|M, A=1 mod p, so p does not divide d and its character on d is +1. For any prime ell|d, ell does not divide M and 2M^2=-1 mod ell. Thus (-2/ell)=+1, giving ell=1 or 3 mod 8 by the supplementary laws of quadratic reciprocity. Since d=3 mod 4, Delta=4d. For the size estimate, log Delta <= log 108+2 sum_{p in S(n)} log p. The e=1 sum is at most theta(n/2)-theta(n/3)+O(log n)=n/6+o(n) by the prime number theorem; all e>=2 primes are <=sqrt(n/2), with total log weight O(sqrt(n)). This proves the asymptotic estimate.

Explicit bound without any analytic prime theorem: put N=floor(n/2), m=floor(n/3), k=N-m. All e=1 primes divide binomial(N,k), as they exceed both m and k. The binomial expansion of (1+1/2)^N bounds that coefficient by (3/2)^N 2^k. Thus

 log Delta <= log 432 + n log(3/2) + (n/3)log 2
              + 2 sqrt(n/2) log sqrt(n/2).

For n>=10^6 the last term divided by n decreases and is <0.01; log(432)/n<0.001; log(3/2)<0.406, log 2<0.694, and log 2>0.69. The displayed expression is therefore strictly below n log 2.

The actual second-band seed C_n=(2^n+1)/3, for odd square n>1, has squarefree kernel d_actual=3 mod 8, with 3 not dividing it (LTE: v_3(C_n)=v_3(n) is even). Every prime factor of C_n other than 3 has ord_p(2)=2r, r odd dividing n; the supplementary laws then imply p=1 or 3 mod 8. Indeed if p=5 mod8, 2 is a nonsquare and its order has the full 2-part 4 of p-1; if p=7 mod8, 2 is a square and its order is odd. Neither is possible. The constructed d matches the mod-8 and prime-factor congruence restrictions, and fits inside the elementary conductor envelope for the actual seed (4C_n>2^n). It need NOT satisfy the much stronger order divisibility r|n; nor is d claimed to be sf(C_n). Therefore no theorem based only on those coarse restrictions, an exponential conductor upper bound, and generic quadratic-character distribution (even assuming GRH) can force a nonsingular second-band witness. The explicit countermodel is available separately for every hard-quarter degree above the stated threshold. This does not show that GRH cannot help with the actual seed.

## 2. Uniform pointwise exponent-compression obstruction

Fix A0>0. For integers n,e>=1 define P=(n/2)^(1/e), alpha=(2/3)^(1/e), I=(alpha P,P], h=(1-alpha)P and B=h/log P. Assume P tends to infinity and 1<=e<=(log P)^A0. Let E be the primes in I for which ord_p(2) has a prime divisor Q>P^0.55. Every p in I has 2p^e<=n<3p^e. Then unconditionally |E|>= B/5 for all sufficiently large P (depending on A0).

Proof of the prime-selection input (adaptation of #228 section 3, now for each individual n and e). PNT with arbitrary fixed logarithmic power savings gives #I primes=(1+o(1))B, and sum log(p-1)=(1+o(1))B log P. Here h is comparable to P/e. Expand log(p-1) as sum_{ell^j|p-1} log ell. For ell^j<=P^0.49, BV for the two endpoints (each comparable to P) gives total at most (0.49+o(1))B log P using sum_{ell^j<=z} log ell/phi(ell^j)=log z+O(1), which follows from Mertens' prime theorem and a convergent prime-power correction. The error, after weighting and dividing by min log p for the prime count, is O_D(P log^(-D) P) for any fixed D by taking the BV exponent larger; the moduli P^0.49 are below sqrt(endpoint)/log^C(endpoint). Take D>A0+3. No uniformity in a growing BV exponent is required.

For ell^j>P^0.49, j>=2, count multiples among integers <=P by P/ell^j. For ell<=P^0.245 the tail is O(P^0.51) per ell (geometric series); for ell>P^0.245 it is O(P/ell^2). Even with log weights this is O(P^0.755 log P), hence o(B log P). For P^0.49<ell<=P^0.55 use interval Brun-Titchmarsh, with modulus ell<h for large P, reduced residue 1 and bound 2h/((ell-1)log(h/ell)) (or the stronger version with the lower-order term). By partial summation with Mertens' theorem, the contribution is at most (2 log(0.51/0.45)+o(1))B log P. Indeed log(h/ell)=(1-log ell/log P+o(1))log P uniformly, and the weighted integral is 2 integral_{0.49}^{0.55} dt/(1-t). The leftover coefficient 1-0.49-2log(0.51/0.45)>0.25. Since each p contributes at most log P, at least (0.25-o(1))B primes have a prime Q>P^0.55 dividing p-1. Q is unique and occurs once. If Q does not divide ord_p(2), that order is <P^0.45. Such primes divide the product of 2^j-1 over 1<=j<P^0.45, whose log is O(P^0.9); hence there are O(P^0.9) of them, o(B). This proves |E|>=B/5.

Inputs: classical unconditional PNT with logarithmic power savings and Mertens' prime theorem, Bombieri-Vinogradov (Kedlaya, https://kskedlaya.org/ant/chap-bombieri.html, Theorem 17.1, applied separately at two endpoints), interval Brun-Titchmarsh (same chapter, Exercise 17.2(2), or the usual Montgomery-Vaughan inequality). Constants are asymptotic, may depend on fixed A0; no explicit threshold claimed. No GRH.

For ANY integer H with 0<=H<n, let E_H be those p in E for which 2^n=2^r mod p for some integer -H<=r<=H (negative exponents use inversion). Then the following deterministic, pointwise inequality holds:

 |E_H| <= (2H+1) floor(log(2n)/(0.55 log P)) P^0.45.

For fixed r, Q divides n-r, a positive integer <=2n. That integer has at most floor(log(2n)/(0.55 log P)) distinct prime divisors Q>P^0.55. Each Q permits at most P/Q<=P^0.45 primes p<=P congruent to 1 mod Q. Union bound over the 2H+1 exponents proves the inequality. In particular

 |E_H|/|E| = O((H+1)e^2 log P / P^0.55).

Thus for every fixed c>0, H=floor(c sqrt(P)/log P) captures only o(1) of E, uniformly for the stated exponent range, even allowing a DIFFERENT reduced signed exponent at each prime. This rules out the direct strategy of exactly replacing 2^n by 2^r modulo most of these primes with |r| at the generic GRH-small-conductor scale. It is stronger than a single common-period obstruction. It does not rule out equality of quadratic characters without equality of base powers, a conductor smaller than the exponent bound, rational functions of powers, or special cancellation in the actual seed.

There is also a square-specific strengthening for e=1: for n=s^2 and sufficiently large s, P^0.55>2s. For every p in E, and every integer 0<=a<s, 2^(s^2) != 2^(a^2) mod p. Otherwise Q|(s-a)(s+a), impossible because both factors are positive and <Q. Consequently restricting the replacement exponent to smaller nonnegative squares fails at ALL primes in E, even if the reduced exponent is not required to be small. The analogous signed statement holds at an individual such Q=3 mod4, because s^2+a^2=0 mod Q would force Q|s and Q|a.

## 3. Relation to the remaining pointwise obligation

#151 gives the nonsingular second-band criterion for odd squares; the reduction via the monic resultant also works for p|s as in #209/#228. At n=25 (hard quarter 24<=n<28), the only p>=5 in any second band is 11, and 2^25=-1 mod11. So the unrestricted all-hard-quarter assertion using only nonsingular p>=5 is false, as already recorded in prior work. This does not refute the claim above the established finite coverage. #222 reports arithmetic evidence through s=100000001, with small exceptions treated separately, not a kernel certificate of that whole range.

#228 proves a candidate average exceptional-set bound, not pointwise selection; #182 gives a sufficient GRH conductor condition and explicitly distinguishes the unproved lower estimate for the actual conductor from its elementary upper bound. The two results here exclude specific proposed shortcuts around these obstacles, but do not establish finiteness of the actual exceptional set. They do not improve a density exponent, and no finite cutoff for the actual target is claimed.

A remaining viable mathematical obligation is a pointwise signed character estimate on a suitable subset of admissible primes for the ACTUAL function p -> (3(2^(s^2)+1)/p), exploiting relations beyond exact exponent reduction; alternatively use nonzero higher-band witnesses or singular valuations. The countermodel does not model those different polynomials. Need a new relation enforcing a negative sign for each sufficiently large s, not merely in almost all s.

## 4. Reproducibility and handoff

Python 3.13.5 / SymPy 1.14.0 local arithmetic checks passed: 11 norm examples, 84 local congruences, 4 factored kernels, n=25 control; 12 exponent bands, 9591 eligible primes, 169 short signed matches, 8516 smaller-square noncompression checks. Floating powers/logs in the small diagnostic are used for threshold selection and the displayed real bound, not for primality, modular order, modular congruences or the proof. These finite checks do not verify the asymptotic analytic inputs or prove any new degree coverage.

Lean 4.36.0 now contains `Yamamura.Research.PointwiseCompressionBarrier`: kernel-reduced exact small-seed factorization, countermodel congruence classes, finite-control counts, signed-match scarcity comparisons, and replay dimensions. The elementary norm countermodel, multiplicative-order divisibility count, prime-selection input, signed exponent-reduction bound, and analytic GRH comparison remain unformalized. Local verification: PASS exact Python/SymPy checker (11 norm examples, 84 congruences, 4 factored kernels, 12 bands, 9,591 eligible primes, 169 short signed matches, 8,516 noncompression controls); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). First remaining formal obligation: elementary norm countermodel and multiplicative-order divisibility count, then analytic prime-selection input. Next commands from pinned checkout:
  python3 Yamamura/Research/check_pointwise_compression_barrier.py
  lake exe cache get
  python3 -m unittest discover -s tests
  python3 scripts/verify.py

Draft candidate/refutation evidence only; do not mark formal or linked.
