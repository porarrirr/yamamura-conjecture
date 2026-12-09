# Quantitative factorwise witness escape in every large hard quarter with prescribed prime-root pattern

Refs #1 (target/exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7545552630), #227/#250/#283/#294/#296/#297/#301/#305/#308/#310/#312/#320/#323/#325/#327/#328, latest #329. Primary role: refutation research of restricted witness strategies, not Yamamura. Credit #294/#296/#297 for quantitative growing pools for unrestricted odd squares, #163 for fixed-prime-base composite escape, and #323 for factorwise fixed-pool escape in prescribed prime patterns. The new candidate is a quantitative growing pool with prescribed root factorization (in particular **prime** root) in **each sufficiently large hard quarter**, via an unconditional uniform AP interval theorem. No new degree coverage or universal proof.

## Theorem (prose candidate)

Fix positive integers e_1,...,e_r and a fixed band cap J>=2. There are constants c>0 and k_0, depending only on this pattern and J, such that for each integer k>=k_0 there exist distinct odd primes q_i>3, s=prod q_i^e_i, n=s², with
    (3/2)2^k < n < (7/4)2^k.
Put B=floor(c k^(1/3)), Y=B³. For every actual cyclotomic factor R_d=Res(Phi_d,L F_n), L=lcm(1,...,n), d|n,d>1:
* R_d=1 mod 8;
* R_d=1 mod p for every odd prime p<=B;
* R_d=1 mod p for every odd prime p<=Y whose leading digit m=floor(n/p^a), p^a<=n<p^(a+1), satisfies m<=J.

In particular both factors R_q,R_(q²) of prime-square degrees are individually local squares at every such p; all these primes fail as discriminant witnesses. For r=1,e_1=1 the roots are prime, not general integers. Thus any universal detector bounded by p<=c' (log n)^(1/3), or using only fixed bands <=J with p<=c'' log n, fails on actual hard prime-square inputs in each large quarter (constants sufficiently small). The theorem does not assert that the rational discriminant is square or that any of the inputs are outside #250's finite certificates; no upper bound on the least witness is obtained.

## 1. Exact harmonic reduction and factorwise residue

Write F_n(X)=1+sum_(j=1)^n X^j/j. For odd p<=n, with a,m as above and u=L/p^a a p-unit, A=L F_n has reduction
    A(X)=u X^(p^a) g_m(X)^(p^a) in F_p[X],
    g_m(X)=sum_(j=1)^m X^(j-1)/j.
Indeed only j divisible by p^a have nonzero coefficients, and Frobenius fixes their residual denominators. g_m(0)=1, deg g_m=m-1<=p-2. Define T(p,m)=lcm(p,p-1,p^b-1 : 1<=b<=m-1). Suppose every q_i=1 mod T(p,m). In particular p does not divide n. Every root alpha of g_m is nonzero and has degree b<=m-1 over F_p, hence alpha^(q_i)=alpha. Consequently alpha^v=alpha for every v|n. If alpha!=1, the cyclotomic Mobius identity gives
    Phi_d(alpha)=prod_(v|d) (alpha^v-1)^mu(d/v)
                =(alpha-1)^sum_(v|d)mu(d/v)=1,
as d>1 and all terms are nonzero. If alpha=1, Phi_d(1) is q_i for a prime-power conductor, or 1 otherwise, thus again 1 mod p. This uses the actual harmonic roots, and works with repeated roots since the resultant is a product with multiplicities. By resultant reciprocity (phi(d) even) and leading coefficient 1/m,
    Res(Phi_d,g_m)=m^(-phi(d)).
The monomial norm Res(Phi_d,X)=1. Therefore R_d=(u/m)^{phi(d)} mod p (Frobenius does not change a residue in F_p). Since p-1 divides q_i-1, it divides phi(d), so R_d=1 mod p. For m=1 the same conclusion follows directly (g_m=1). For prime-square conductors one can alternatively obtain the polynomial congruence Phi_q=Phi_(q²)=1 mod g_m: (X-1)g_m divides X^q-X, as q-1 is a multiple of p and all nonzero root orders, making the multiplicities at least p. Dividing by X-1 gives the claim; substitution X^q gives the upper conductor. No assumption about singular lifts or density of harmonic roots is needed.

## 2. Individual dyadic norm congruence

For k>=2 and n in the hard quarter, put u_2=L/2^k and H=2^(k-2). The reduction of A mod 8 is
    u_2 P(X^H), P(X)=4X+2X²+4X³+X⁴+4X⁵+6X⁶.
The six terms are precisely indices j=iH, i=1,...,6; all other coefficients including the constant vanish mod 8 for k>=3. Raising an odd-order root to H permutes its orbit; the norm of u_2 is 1 mod 8 since phi(d) is even. Write P(X)=X^4(1+2C(X)+4E(X)), C=X^(-2)+3X², E=X^(-3)+X^(-1)+X. The monomial has norm 1. If c_d(t)=sum_(z primitive d)z^t is the integral Ramanujan sum, expanding the product mod 8 gives
    R_d = 1+2 Tr C+4 Tr E+4 e_2(C) mod 8.
Tr C=4c_d(2), Tr E=c_d(3)+2c_d(1). In the cyclotomic integer ring mod 2, pair z with z^(-1); the two C-values coincide. The cross-pair terms of e_2 vanish mod 2 and the within-pair contributions are C(z)^2=z^(-4)+z^4. Thus e_2(C)=c_d(4) mod 2 (rational integers can be reduced mod 2 here because the cyclotomic ring is integral over Z). Since 3 does not divide d, and d is odd, c_d(3)=c_d(4)=mu(d). The two terms of coefficient 4 cancel, proving R_d=1 mod 8. This also independently gives the dyadic squareclass for these degrees, consistent with #227. We restrict k>=3 to avoid the constant term issue at k=2.

## 3. Quantitative prime-root construction

For integer B>=3 let Y=B³ and let M be the lcm of:
  - T(p,p-1) for odd primes p<=B;
  - T(p,min(J,p-1)) for odd primes p<=Y.
By log lcm <= log product and Chebyshev theta(t)=O(t), the first part has log <= sum_(p<=B) [log p+sum_(b=1)^(p-2) b log p+log p] = O(B³), and the second O_J(theta(Y))=O_J(B³). Hence log M<=C_J B³ for some absolute-in-k constant C_J.

We use the following unconditional, effective fixed-relative-interval AP consequence of J. Thorner and A. Zaman, "Refinements to the prime number theorem for arithmetic progressions", Math. Z. 306 (2024), DOI 10.1007/s00209-023-03414-3, https://arxiv.org/abs/2108.10878, arXiv v2 Theorem 1.1 and (1.7),(1.8). For any fixed 0<delta<1 there is A_0 such that for all sufficiently large x and 2<=M<=x^(1/A_0), the interval ((1-delta)x,x] contains a prime 1 mod M. To check: take epsilon=1/100 and delta_1=1/100, delta_2=1/A_0 in (1.8), with h=delta*x>=x^(1-delta_1) eventually and A_0>=100; even the exceptional-zero theta=32/37 satisfies delta_1+(3/2)delta_2<=1-theta-epsilon. The relative error in Theorem 1.1 is bounded by C_epsilon exp(-c_epsilon log x/(log M+o(log x))). For fixed delta and large x the denominator is <=2 log x/A_0. Increase A_0 until this error is <1/2. The main term lambda*h/phi(M)>0, even if an exceptional real zero exists. Hence the prime exists; no RH, GRH or unproved prime gap assumption. This is a consequence of the stated uniform theorem, not of Linnik's least-prime bound alone.

Put E=sum e_i, t=2^(k/(2E)). Choose distinct positive real constants a_i with prod a_i^e_i=sqrt(13/8) (e.g. normalize distinct powers of 2 by a common factor). Choose fixed delta>0 small enough that intervals ((1-delta)a_i t,a_i t] are disjoint and (1-delta)^(2E)*(13/8)>3/2. Any choice of q_i in these intervals has (3/2)2^k<n<=(13/8)2^k<(7/4)2^k. Choose c>0 so small that C_J c³ < (log 2)/(4 E A_0). Then B=floor(c k^(1/3)) tends to infinity and log M <= C_J c³ k < log(a_i t)/A_0 for each i and sufficiently large k. The AP interval theorem produces distinct primes q_i=1 mod M in the required intervals. They exceed 3 and Y since they grow exponentially in k whereas Y=O(k). Section 1 applies simultaneously to all requested odd primes (p<=Y<=n) and all factors; Section 2 handles 2. Since n is square, the discriminant squareclass equals prod R_d (disc=n L^(1-n) prod R_d, positive sign for n=1 mod 4). Hensel's lemma at odd p and the 2-adic unit criterion prove the local-square conclusion. Since log n=k log 2+O(1), this gives the two stated growing cutoffs. The same method also makes each ramified prime q_i a nonissue only when separately justified; no general ramified claim for composite n is made. For prime square, q itself is a local square by the familiar A mod q=uX^(q²) argument and phi(d) multiple of q-1 (#305/#307).

## 4. Scope and verification

This obstructs a universal bounded-small-prime or bounded-band small-prime selector even after restricting to prime roots or any fixed prime exponent pattern, and does not contradict a selector at larger primes, other bands, or a genuinely global proof. The theorem does not construct global equal squarefree kernels, prove that D=1, remove the large shallow common support or the repeated-valuation problem of #301/#327/#328, or close #310/#312's explicit formula gap. The existing #294 unrestricted-root construction gives an explicit constant and simpler elementary proof, and #323 already supplies qualitative prescribed-pattern escape; the new delta is the combination with growing cutoffs and every sufficiently large quarter for prime-root and fixed-pattern cases, not a constant improvement. No assertion of literature priority beyond the reviewed repository material.

Exact Python/SymPy controls (standalone local equivalent): 50 polynomial period controls (p=3,5,7,11,13,17, all digits), six direct actual odd-prime norm residues, eight hard-quarter mod-8 resultant controls (q=5,7,29,41) and additional direct q=5,7 coefficient/resultant comparisons. No huge resultants were computed, and the analytic theorem is invoked in prose, not empirically tested. Lean 4.36.0 now contains `Yamamura.Research.PrimeSquareGrowingEscape`: kernel-reduced exact hard prime-square degrees and hard-quarter bounds, representative finite root-order periods, dyadic coefficient-list shape, and control dimensions. The finite-field root-order/resultant congruences, Ramanujan mod-8 expansion, and AP interval theorem remain unformalized. Local verification: PASS exact Python/SymPy replay (50 polynomial period controls, 6 direct actual odd-prime norm controls, 8 hard-quarter mod-8 resultant controls); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). No changes to fixed Target, Result, route, graph, workflow or verifier. Draft only. First remaining formal goal: prove finite-field root order and cyclotomic resultant congruence, then Ramanujan mod-8 expansion. AP interval theorem is an external published unconditional input and not formalized here. Next: python3 Yamamura/Research/check_prime_square_growing_factorwise_escape.py; lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. Remaining mathematical goal: find a degree-adaptive actual witness beyond the excluded ranges or prove an odd valuation in the complete actual norm product.

## Lean root period input

`Yamamura.Research.RootPeriodInput` kernel-checks the finite-field root-period inputs: period composition (`x^T = 1` implies `x^(T·k) = 1`), exact-order divisibility transport, the geometric quotient evaluation `∑x^i = (x^n−1)/(x−1)` for `x ≠ 1`, geometric-sum vanishing at nontrivial period roots, and the denominator-layer cancellation. Registered as graph node `root-period-input`. The full finite-field root-period resultant lemma, Ramanujan norm expansion, and Thorner–Zaman analytic interface remain unformalized.
