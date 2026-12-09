# Prime-square lifted support counts and a Band-1 GRH collision-mass obstruction

Refs #1 (target/exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7544308180), #235/#251/#253/#255/#256/#276/#283/#284/#288–#295. Primary role: mathematical research. Prose proof candidate; no graph promotion. This does not close the prime-square branch.

## 1. Actual norms and a new unconditional small-support bound

Let q be any odd prime, n=q², L=lcm(1,...,n), A=L F_n, and U=Res(Phi_q,A), V=Res(Phi_(q²),A). Both are positive odd integers (conjugate pairing and the leading mod-2 monomial); using F_n rather than A changes each by the square L^phi(d). The discriminant has squareclass [UV]. Write sf for the positive squarefree kernel. Let C be the set of primes with odd valuations in BOTH U and V. Split C into C_small={p<=q²} and C_large={p>q²}. The following bound is for actual norms, not for Phi_(2d)(2).

For every p|V with p!=q, let B=ord_q(p). Necessarily ord_(q²)(p)=B, or equivalently p^B=1 mod q². Indeed the lifting defect J in #253 is either 1 or q. The latter would imply q(q+1)B<=q², which is impossible. At p=q, the reduction of A is a nonzero scalar times X^(q²), so both U and V are units. At p=2 the same monomial argument applies. For odd valuation, the unramified cyclotomic norm valuation is a multiple of B (sum of local valuations times the residue degree), so B is odd. In particular B divides the odd part of q-1. This lifting exclusion is a specialization of #253, not new.

**New quantitative bound.** For each odd divisor B of q-1 let
    P_B=floor(q²/(2B+1)),
    T_B=min(phi(B), floor((sqrt(1+8B(1+floor(P_B²/q²)))-1)/2)).
Then the number of p in C_small of order B is at most T_B, and is zero for B=1.

Proof: For p<=n, p!=q, let p^e be the largest p-power <=n, and m=floor(n/p^e)<p. A mod p is a nonzero scalar times H_m(X)^(p^e), where H_m(X)=sum_(j=1)^m X^j/j. Common divisibility of U,V forces irreducible factors of H_m of degree B, one with primitive order q and one with primitive order q². They are disjoint, neither equals X; since X|H_m, 2B<=m-1. Hence p<=P_B. For B=1, p=1 mod q² is impossible in this range. For general B, each such prime is a distinct residue mod q², of exact order B, giving the bound phi(B) since the unit group mod q² is cyclic.

Now take all unordered pairs with repetition of these primes. Unique factorization makes their integer products distinct. Every product lies in the subgroup of solutions of x^B=1 mod q², of size B, and is <=P_B². Each residue has at most 1+floor(P_B²/q²) positive representatives in that range. If there are t primes, t(t+1)/2<=B(1+floor(P_B²/q²)). This proves T_B. No distribution assumption on lifted roots is required.

For B<=q^(2/3), use t<=B. For B>q^(2/3), the pair bound gives t<=sqrt(2B+q²/(2B))<=2q^(2/3), because B<q. Consequently
    |C_small| <= sum_(B odd, B|q-1, B>1) T_B
               <= 2 q^(2/3) tau(q-1),
    sum_(p in C_small) log p <= 4 q^(2/3) tau(q-1) log q = o(q).
The last assertion uses tau(k)=O_epsilon(k^epsilon) with epsilon<1/3. More precisely the bounds are O_epsilon(q^(2/3+epsilon)) and O_epsilon(q^(2/3+epsilon) log q).

A useful one-sided variant: replace P_B by floor(q²/(B+1)) and use the same pair argument to bound the number of odd-valuation primes p<=q² of V alone, since B<=m-1. The same exponent 2/3 follows (constant 2 suffices). Thus if U has more small odd-valuation primes than this explicit upper-layer budget, UV is unconditionally nonsquare. This criterion only needs odd support of the lower actual factor and q, not evaluation of V. No new finite degree meeting the criterion is asserted.

## 2. New conditional obstruction from the actual common kernel

For any positive squarefree D>1 let Q be the conductor of its real primitive quadratic character chi. Assume RH for zeta and GRH for L(s,chi). We prove the following auxiliary assertion: if chi(p)=1 for every prime p in (q²/2,q²), then
    log Q >= c_1 q - O(1),
    c_1=16 sinh²(a/2)/(2a*2^(1/4))=0.292162488880...,
    a=log(2)/4.
The O(1) is absolute. In particular every fixed c<c_1 eventually gives a contradiction if log Q<=c q.

Proof (Band-1 version of the smoothing method of #274/#276/#283): put u0=log(q²/sqrt(2)), psi(u)=(2a-|u|)_+, g(u)=psi(u-u0)+psi(-u-u0). The positive-side support of g is [log(q²/2),log(q²)]. The Fourier transform psi_hat(t)=(2 sin(at)/t)² is nonnegative for real t, and psi_hat(i/2)=16 sinh²(a/2). Since 2a<log 2, the explicit formula at psi has no prime-power terms. Its zero sums are 2a times an absolute constant for zeta and 2a times (log Q + an absolute constant) for chi. All sums run over nontrivial zeros with multiplicity; both characters are even, and the Gamma terms agree. With RH/GRH, |g_hat(t)|<=2 psi_hat(t) at all zeros. Subtract the chi formula at g from the zeta formula at g, using g(0)=0 and cancellation of Gamma terms. Exactly as in #283, division by 4a yields
    S = sum_(q²/2<k<q²) Lambda(k)(1-chi(k)) psi(log k-u0)/(2a sqrt(k))
      >= c_1 q - log Q - O(1).
Here the poles contribute at least c_1 q since g_hat(i/2)+g_hat(-i/2) >= 2*16 sinh²(a/2)*q/2^(1/4). The fixed Gamma integral at psi converges, by the O((1+|t|)^-2) Fourier decay. No numerical bound on it is needed.

By the assumed splitting, exponent-one terms vanish. The exponent-two terms can occur only at ramified primes, with total <=sqrt(2) log Q/q. For exponent j>=3, the number of integers p with p^j in this interval is <=q^(2/j), and each weighted term is <=2sqrt(2) log(q²)/q. There are O(log q) possible exponents. Their sum is O(q^(-1/3)(log q)^2)=o(1). Hence
    (1+sqrt(2)/q) log Q >= c_1 q - O(1),
proving the auxiliary assertion, without assuming an upper bound for Q beforehand.

**Collision-mass theorem.** Assume RH and Dirichlet GRH for the character of sf(U) whenever sf(U)>1. If U is nonsquare but UV is square, then
    sum_(p in C_large) log p >= c_1 q - O(q^(2/3) tau(q-1) log q) - O(1).
In particular, for any fixed 0<c<c_1, for all sufficiently large odd prime q, the two explicit hypotheses
    U nonsquare,
    product_(p>q², v_p(U) and v_p(V) odd) p <= exp(c q)
imply disc(F_(q²)) is nonsquare under the stated RH/GRH. The condition can be weakened to V nonsquare, by applying GRH to the actual character of sf(V) instead. This is not a GRH-only proof.

Proof: For p in (q²/2,q²), L F_n mod p is a nonzero scalar times X^p. The monic resultants with Phi_q and Phi_(q²) are nonzero squares mod p: the scalar occurs to even degree and the norm of X is 1. Thus chi_D(p)=1 at every such prime for D=sf(U)>1. Under UV square, D=sf(V)=product_(p in C) p. The preceding auxiliary lower bound and Q<=4D give log D>=c_1 q-O(1). Subtract the unconditional small-support mass bound in section 1. All claims apply independently of the dyadic quarter.

This uses the actual common squarefree kernel, not the auxiliary seed conductor log sf(Phi_(2q)(2)). It avoids the 5.346 constant gap of #283 **when the two explicit hypotheses hold**, rather than improving that seed threshold. In particular if C_large is empty, nonsquareness of either individual factor suffices under RH/GRH for all sufficiently large q. Conversely, under square cancellation and individual nontriviality, an exponentially large product of lifted common primes above q² is mandatory. Split primes are not ruled out.

## 3. Infinite family with unconditional individual nontriviality

The first hypothesis of the collision-mass theorem can be made unconditional on an infinite family of prime roots in the hard quarter, without using the low-conductor threshold of #283.

Take q prime, q=5 or 11 mod 12, and 2*13^e<=q²<3*13^e for some e>=1. Here q!=13. At p=13, reduce 13^e F_n modulo 13 to (X+X²/2)^(13^e). For d=q,q², the norm has squareclass of E_d=Phi_(2d)(2) mod 13 whenever E_d is nonzero, since 2^phi(d), 13^(e phi(d)), and the scalar converting to A are squares. This is the Band-2 bridge in #283, not identification of E_d with the actual rational norm.

E_q=(2^q+1)/3 equals 11 or 7 mod 13 for q=5 or 11 mod 12 respectively. Both are nonsquares. Since q²=1 mod 12, E_q E_(q²)=(2^(q²)+1)/3=1 mod 13, so E_(q²) is also a nonsquare. Thus both actual U and V are nonsquares, and their product is locally square at 13. This last fact is important: the certificate is not itself a discriminant witness. Under RH/GRH for the actual U character and the large common-support bound of section 2, however, the full discriminant is nonsquare. No hypothesis on the auxiliary conductor is needed.

Infinitely many such q are in the third dyadic quarter: by irrationality of log_2(13), infinitely many e satisfy (5/2)13^e/2^k in (1.60,1.65) for an integer k. The interval [(0.99)(5/2)13^e,(1.01)(5/2)13^e] lies inside both required degree windows. Its square-root interval has fixed positive relative length. The prime number theorem in each reduced progression 5,11 mod 12 supplies prime q in it for all sufficiently large such e. Thus these individual-factor certificates exist beyond any fixed search range. We do NOT assert that the large common-support hypothesis holds infinitely often, or that this conditional theorem adds a newly verified degree. Examples of the individual certificate: q=887,911,929,941,947,953.

## 4. Limits and handoff

#235's private-support algorithm is complementary; #251/#253 supply the multiplicity/relative-degree obstruction, #255 the incomplete-band capacity and split-prime barrier, #256 actual local-square cancellation at other conductors, #276/#283 the smoothing method, #284 auxiliary rank. Concurrent #289–#295 address power averaging, auxiliary gaps/rank, inflation, ramification, bounded-band barriers and nonsquare-degree audit; no overlapping lifted-subgroup product bound identified in their summaries. This note does not claim independent priority for the existing norm, Band-1/2 and lifting lemmas. The new steps are the pair-product count and the Band-1 actual-common-kernel lower bound, with explicit prime-square consequences.

The missing unconditional step is to prove that at least one actual factor is nonsquare for every remaining prime q and to rule out the exponentially large common odd-support mass above q² (or find a witness bypassing this). In particular the pair-product argument cannot constrain arbitrarily large primes from their residue classes alone. The two factors could both be squares; the analytic lower bound is not applicable in that case. Neither actual large-support control nor a universal factor witness is proved. No complete proof/refutation, no new finite-degree coverage, no edits to target/result/route/graph/STATUS.

Verification: hosted V8 exact integer controls (all integers in tested arithmetic below Number safe limit): 1,376 direct finite-field gcd pairs of H_m with Phi_q and Phi_(q²) for prime q<=43 and odd p<=q² distinct from q; 0 upper-layer hits, hence no positive common-support controls in this range. 29 order-subgroup product budgets, two mod-13 sign controls, six hard-quarter example roots, and a numerical constant sanity check passed. These are finite arithmetic controls, not verification of analytic or universal statements. The checker uses the actual leading reduction, not auxiliary factors for its gcd tests. Lean 4.36.0 now contains `Yamamura.Research.PrimeSquareLiftedSupport`: kernel-reduced mod-13 nonsquare Euler certificates, paired-unit controls, simultaneous Band-2/hard-quarter example rows, progression residues, and finite-control dimensions. The pair-product injection/count, finite-field degree budget, Band-1 norm congruence, explicit-formula interface, and conditional common-kernel synthesis remain unformalized. Local verification: PASS exact V8 replay (1,376 finite-field gcd pairs, zero upper/common hits, 29 order-subgroup budgets, two mod-13 sign controls, six hard-quarter examples); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). Draft PR per AGENTS.md.

First formal goal: prove the injection from unordered prime pairs into integers, count products per residue class, and combine with the degree budget. Then formalize the Band-1 normalized norm congruence and explicit-formula interface. Next commands:
    node Yamamura/Research/check_prime_square_lifted_support.js
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## Lean product input

`Yamamura.Research.PrimePairProductInput` kernel-checks the first formal goal input: unordered prime pairs inject into their integer products, the triangular pair count `t(t+1)/2 = choose(t+1, 2)`, and its monotonicity for budget comparison. Counting representatives per residue in the order-B subgroup, the GRH explicit formula input, and the actual-kernel collision mass composition remain unformalized.
