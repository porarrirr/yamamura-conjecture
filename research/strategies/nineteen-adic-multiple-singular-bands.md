# Multiple singular 19-adic bands and third-digit parity (candidate)

Refs #1 (target/exploration), #21, #77 and #75. Primary role: mathematical research. No selected route, graph or target change. Lean not run. This is a candidate proof of a sufficient condition, not a complete solution.

## Exact theorem candidate

Let p=19, n odd, 9|n, p∤n, and e>=2 with p^e<=n<p^(e+1).
Write m=floor(n/p^e), r=floor(n/p^(e-1)) mod p, t=floor(n/p^(e-2)) mod p.
For m in {5,7,8,10}, the following conditions imply v_p(disc F_n) is odd.

* m=8: every r,t.
* m=7: r!=12.
* m=5: r=1 or 9, except for the deep t values specified below.
* m=10: r=1,4,15, except for the deep t values specified below.

For the last two bands, one singular linear value has valuation exactly 2 and the other exactly 1, so their combined valuation is 3, unlike the generic combined valuation 2. No conclusion is drawn in the excluded deep cells, or from an even valuation about the local unit.

## Proof of parity reduction

Set A=p^e F_n and G_n=(X^n-1)/(X-1). A is p-integral and reduces to H_m(X)^(p^e), where H_m=sum_{j=1}^m X^j/j over F_p. Since p∤n, all nontrivial nth roots of unity belong to finite unramified extensions of Q_p. Reduction is a bijection on roots of unity of order prime to p; Frobenius orbits of size d give values with a common integer valuation. Their total contribution to v_p Res(G_n,A) is d times this integer, hence even whenever d is even. Any nonsingular root has valuation zero. The discriminant identity gives

v_p(D_n) = v_p Res(G_n,A) - e(n-1).

The last term is even. Thus only singular roots of odd residue degree matter, independently of the magnitude of the even-degree contributions.

The monic polynomials m H_m/X factor over F_19 as follows:
- m=5: (X-7)(X+2)(X²-8X+1).
- m=7: (X+3)(X+4)(X⁴-9X³+3X²+8X-1).
- m=8: (X+6)(X+7)(X-5)(X⁴+4X³+5X²+9X-8).
- m=10: (X+8)(X-9)(X-8)(X²-5X-3)(X⁴-6X³+X²-9).

The displayed quadratics and quartics are irreducible (the replay tests Frobenius and the gcd with X^(19^(d/2))-X). The only linear roots of odd multiplicative order are, respectively, {7,17}, {16}, {5}, {9,11}; their orders divide 9 and are >1. All are therefore singular roots of G_n for 9|n. No other linear roots can be nth roots of unity for odd n. This argument does NOT assume that the quartic roots are nonsingular. In band 8 the quartic has order 543; e.g. n=20091²=403648281 has 543|n, so simultaneous singularity actually occurs. The degree-four norm contributes an even valuation without requiring a lift.

## Third-digit computation

For a singular linear residue a, let z be its Teichmueller lift modulo p³ (z=a^(p²) mod p³, z^p=z). Put S(B)=sum_{1<=j<=B,p∤j} z^j/j in Z/p³. Group the terms k=p^(e-i)j by their p-valuation. Terms with i>=3 vanish modulo p³. Since z^p=z,

A(z) = [e=2]p² + S(m) + p S(mp+r) + p² S((mp+r)p+t) (mod p³).

This formula applies to the actual nth root in Q_p: its order divides 9 and Teichmueller lift is unique. It does not assume an approximate root is exactly an nth root without justification.

The following finite table lists exactly the r at which A(z) is zero mod p². In those rows the last two columns give the t for which it is zero mod p³; an empty set means valuation exactly 2 for every t. Every r not listed has valuation 1. The e>=3 table uses the vanishing constant p^e.

|m|a|r with v>=2|t with v>=3, e=2|t with v>=3, e>=3|
|---|---|---|---|---|
|5|7|1|none|4,16|
|5|17|9|0,2,5|none|
|7|16|12|none|5,14|
|8|5|none|n/a|n/a|
|10|9|1|none|13,16,18|
|10|9|4|9|14|
|10|9|15|2,6|14|
|10|11|none|n/a|n/a|

Consequently the theorem follows from the parity reduction. Band 8 provides odd parity even when the higher-degree singular factors are present. Bands 5 and 10 also exhibit actual parity restoration in a two-linear-factor setting.

Examples of square roots s yielding the theorem: 3549 (m=5), 225 (m=7), 237 (m=8), 5031 (m=10), 20091 (m=8 with quartic singularity). All have 19∤s and 3|s. First four lie in the dyadic third quarter, checked by 6Q<=4s²<7Q, Q=2^floor(log_2(s²)). For any fixed admissible m,r,t in the e>=3 table, the interval of n with these digits grows without bound as e grows. Its square-root interval has length tending to infinity, hence contains odd multiples of 3 not divisible by 19. This gives infinitely many odd square degrees for every admissible digit prefix. Moreover log 19/log 2 is irrational, so the left endpoint of each such logarithmic interval visits every dyadic phase densely; a positive-length subinterval lies in the third quarter for infinitely many e. The congruence on s can still be imposed there.

## General higher-digit escape lemma (candidate)

For a fixed linear singular root of odd order and a fixed leading k-digit prefix M_k (k>=1), let M_{k+1}=p M_k+u for 0<=u<p. Work with e>=k+1, so p^e vanishes modulo p^(k+1). Define B_k=sum_{i=0}^{k-1} p^i S(M_{i+1}) at the needed precision, with M_i the first i base-p digits. The same grouping identity holds modulo p^k; on extending a prefix, B_{k+1}(u)=B_k+p^k S(p M_k+u) mod p^(k+1). Consecutive values differ by p^k z^(p M_k+u)/(p M_k+u) for 1<=u<p. This difference has valuation exactly k. Hence, conditional on B_k being 0 mod p^k, at most ceil(p/2) next digits have B_{k+1}=0 mod p^(k+1), and at least floor(p/2) give exact valuation k. For p=19 at most 10 out of 19 children remain deep. Induction bounds the fraction of deeper prefixes with unresolved valuation after h further digits by (10/19)^h. This is a digit-prefix statement, not an unconditional density theorem about integer squares or a pointwise termination bound at a prescribed n. It also supplies infinitely many square degrees with each exact prescribed finite valuation k>=2 at a deep linear seed: extend to depth k using zero children if they exist, then use a nonzero child. Existence at EVERY depth is not asserted (a zero-child set may be empty). For m=5,10 other linear roots retain valuation 1 along these extensions; even k therefore gives additional odd total parity witnesses.

## Verification and handoff

Dependency-free JS replay: `node Yamamura/Research/check_nineteen_adic_bands.js`. Executed the identical check function in a V8 runtime: 15 factor checks, 4332 digit values, 210 direct normalized sums for actual degrees e=2,3, five explicit square witnesses, and the quartic order test passed. Python/SymPy independently generated the factorization and third-digit tables; no full degree-n discriminant computation was performed. Direct sums independently iterate original terms k=1,...,n rather than using digit grouping. Integer arithmetic stays below 2^53. Lean, Lake and Elan were absent in the available shell; repository cache, unit tests, and verifier NOT RUN. First unresolved formal goal: unramified Frobenius orbit valuation sum, then the normalized digit expansion and finite table; the arithmetic parity lemma is kernel-checked in `Yamamura.Research.NineteenAdicParity`. Next: `lake exe cache get; lake env lean Yamamura/Research/NineteenAdicParity.lean; python3 -m unittest discover -s tests; python3 scripts/verify.py`. Remaining pointwise obstacle: produce a witness for every remaining degree, not just these prefixes. No target, graph or route changes.
