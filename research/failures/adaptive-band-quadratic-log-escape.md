# Adaptive leading-band cells improve the quantitative all-prime escape scale

Refs #1 (target/exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7550141094), #202/#214/#227/#248/#283/#294/#296/#297/#323/#331/#332/#334/#342/#378/#391/#396/#397. Primary role: refutation research of a restricted selector, NOT refutation of Yamamura. Main base 00c744462ecc6345bdaab4d24841d3acf07b9029; recent PR listing checked through #400. Credit #294/#296/#297 for quantitative CRT escape, #334 for factorwise prescribed-pattern escape and the dyadic calculation, #342 for higher-precision escape and #396/#397 for the local/global formulations. Distinct delta: partition the degree interval before choosing the modulus, and budget only the actual irreducible factors of the relevant leading band. This replaces the cubic budget with a quadratic one for first-precision all-band escape. It does not improve #342's growing higher-precision congruence.

## Theorem (unconditional prose proof)

Fix positive integers a_1,...,a_t and a fixed band cap J>=2. There is c>0 such that in every sufficiently large third dyadic quarter k there are distinct primes q_i>3, s=prod q_i^a_i, n=s², with

    (3/2)2^k < n < (7/4)2^k,
    B=floor(c sqrt(k)), Y=B²,

such that every actual conductor norm R_d=Res(Phi_d,L F_n), d>1 dividing n and L=lcm(1,...,n), satisfies:

* R_d=1 mod 8;
* R_d=1 mod p for every odd prime p<=B (all leading bands);
* R_d=1 mod p for every odd prime p<=Y whose actual leading band m<=J.

Thus all these local discriminant squareclasses are trivial, with no singular or ramified exception in the specified small-prime range. In particular this holds for genuine prime roots (t=a_1=1); in that case the moving ramified prime q_1 also has all norms 1 mod q_1. The all-band cutoff is c' sqrt(log n), improving the k^(1/3) cutoff of #294/#334/#342 at first precision, while retaining a linear-in-log(n) bounded-band cutoff. Constants depend on the fixed pattern and J. No assertion about high precision, universal existence of witnesses, or exclusion of any degrees from the original conjecture.

## 1. Adaptive cells

Let I_k=[A,C]=[(3/2)2^k,(7/4)2^k]. Fix B for now. For each odd p<=B, partition I_k at every point j p^e (1<=j<=p) at which the leading band m=floor(n/p^e), e=floor(log_p n), can change. Because C/A=7/6<p, at most two exponents e occur on I_k. Thus there are at most 2p cuts for each p. The union leaves at most 1+2B² open cells. Some cell (u,v) has length at least

    2^(k-2)/(1+2B²).

On this entire open interval each small-prime leading digit m_p is constant. Take its middle half if necessary to keep endpoints strict. This step precedes the choice of q_i and n; no circular choice of modulus depending on an already chosen prime root occurs.

## 2. Actual finite-field factor budget

For odd p<=n set e=floor(log_p n), m=floor(n/p^e), u_p=L/p^e, and
    g_m(X)=sum_(i=1)^m X^(i-1)/i in F_p[X].
For e>=1 the actual A=L F_n reduces to u_p X^(p^e) g_m(X)^(p^e). Let g_m have distinct irreducible factors f with degrees b_f and multiplicities h_f. Define
    T(p,m)=lcm(p,p-1, {p^b_f-1 : f|g_m irreducible}).
Every root is nonzero (g_m(0)=1) and lies in F_(p^b_f). Since sum_f b_f<=sum_f h_f b_f=m-1, we have the crucial bound
    log T(p,m) <= (m+1) log p <= p log p.
Repeated factors do not require extra extension degrees. Compare the all-possible-degrees bound sum_(b=1)^(p-2) b log p used for an unknown band in #334/#342.

If every q_i=1 mod T(p,m), every root alpha of g_m satisfies alpha^q_i=alpha, hence alpha^v=alpha for all v|n. For alpha!=1 use the cyclotomic Mobius formula Phi_d(alpha)=prod_(v|d)(alpha^v-1)^mu(d/v)=1. For alpha=1, Phi_d(1) is 1 or one of the q_i, hence also 1 mod p. This holds for roots with any multiplicity. Since phi(d) is even, resultant reciprocity gives Res(Phi_d,g_m)=m^(-phi(d)); the monomial norm is 1. Frobenius fixes the resultant residue in F_p. Thus the ACTUAL integral norm R_d=(u_p/m)^phi(d)=1 mod p, using p-1|q_i-1 and hence p-1|phi(d). The case m=1 uses g_m=1. This is the factorwise residue identity credited to #334, not a new local formula.

Use the modulus M=lcm(2, {T(p,m_p): odd p<=B}, {T(p,m): B<p<=Y, 1<=m<=min(J,p-1)}). For Chebyshev theta(x)=sum_(p<=x) log p=O(x),
    log M <= log 2 + B theta(B) + C_J theta(Y) = O_J(B²+Y)
with C_J=sum_(m=1)^J(m+1). With Y=B² this is O_J(B²). Including p,p-1 for each large p is harmless. The prime-root progressions are all 1 mod M and are reduced.

## 3. Uniform existence in the chosen cell

We use the published unconditional Thorner–Zaman, Refinements to the prime number theorem for arithmetic progressions (Math. Z. 306 (2024), arXiv:2108.10878v2, Theorem 1.1 and equations (1.7)-(1.8), https://arxiv.org/pdf/2108.10878). Directly check the uniform short-interval consequence needed here: for every fixed C_0,A_0>0 there is a sufficiently small fixed delta>0 so that, for x large, h>=x/(C_0(log x)^A_0), 4<=h<=x, and 2<=M<=x^delta, the interval (x-h,x] contains a prime 1 mod M.

Indeed choose epsilon=1/100 and delta_1=1/100 in (1.8), delta_2=delta<=1/100. Then delta_1+(3/2)delta_2 < 1-32/37-epsilon, so the condition on the main term holds even in the exceptional-zero case. The relative error of Theorem 1.1 is bounded by C_epsilon exp(-c_epsilon log x / D), where D=log M+o(log x), uniformly here because log(x/h)=O(log log x). For large x, D<=2 delta log x. Choose delta small enough that C_epsilon exp(-c_epsilon/(2 delta))<1/2. The main term lambda h/phi(M) is positive; the prime exists. No fixed-modulus PNT is applied to a moving modulus; no GRH and no assumption on absence of exceptional zeros.

Let E=sum a_i and N_0=(u+v)/2. Set t_0=N_0^(1/(2E)). Choose distinct positive constants A_i with prod A_i^a_i=1, for example distinct powers of 2 divided by their weighted geometric mean. Around each A_i t_0 choose an interval of relative radius eta=c_E/(1+B²), with c_E>0 sufficiently small independent of k, so that every tuple in those intervals satisfies u<prod q_i^(2a_i)<v. This follows from the cell length lower bound relative to N_0 and the bound (1±eta)^(2E)=1+O_E(eta). Intervals are disjoint for large k. Their upper endpoints x_i have log x_i=(log 2)k/(2E)+O(1), and lengths h_i are at least x_i/(C_E(1+B²)). Take B=floor(c sqrt(k)), Y=B² with c small enough that the O_J(B²) bound on log M is at most delta log x_i for all large k. Then h_i>=x_i/(C'_E log x_i), and the uniform theorem supplies one distinct q_i=1 mod M in each interval. The q_i exceed Y and 3. By construction all actual m_p for p<=B are the selected digits, so the congruences in Section 2 apply. The fixed-band congruences for B<p<=Y follow from the additional factors of M. For t=1,a_1=1 at p=q_1 the band is m=1 and A reduces to u_p X^(q_1²); its norm is 1 mod q_1 by Fermat, independently of the above range.

## 4. Dyadic and actual discriminant bridge

For completeness the dyadic argument of #334: k>=3, H=2^(k-2), u_2=L/2^k. Mod 8 the actual A equals u_2 P(X^H) where P(X)=4X+2X²+4X³+X⁴+4X⁵+6X⁶. Raising odd-order roots to H permutes them; the scalar u_2 and the monomial X^4 have norm 1 mod 8. Write P=X^4(1+2C+4D), C=X^(-2)+3X², D=X^(-3)+X^(-1)+X. For primitive d-th roots, product expansion mod 8 gives 1+2Tr C+4Tr D+4e_2(C). The integral traces are Tr C=4c_d(2), Tr D=c_d(3)+2c_d(1), where c_d is the Ramanujan sum. Pairing inverse roots mod 2 makes cross-pair contributions to e_2 vanish, with within-pair contribution c_d(4) in total. Since d is odd and 3 does not divide d, c_d(3)=c_d(4)=mu(d). Thus the expansion is 1 mod 8. This proves the individual actual norms are 2-adic unit squares.

For odd square n the exact discriminant is n L^(-(n-1)) prod_(d|n,d>1) R_d, since F'_n=G_n and the sign is positive. The prefactor is a rational square. Each norm is a p-adic square unit at the specified p by the unit criteria at odd p and 2. Consequently #396's parity and unit tests cannot witness these degrees at any specified p, at any depth. Indeed at odd p<=B all norms are units, p does not divide n and the tame singular gcd is trivial. In #397 every actual Smith p-primary module C_d[p^infty] is zero there and compressed E_D has trivial local class there. This is an actual obstruction to the bounded-selector route, not an abstract countermodel. It does not force E_D to be a rational square.

## 5. Exact finite controls, remaining obligation and verification

Local Python 3.13.5 / SymPy 1.14.0 executed checker:
* adaptive cells at k=36,60,90,126, with B=5,7,11,13 and Y=7,11,17,23 respectively; 34 covered prime/conductor checks of Phi_q and Phi_(q²) modulo the actual g_m by binary geometric remainders (independent of the factorization used for modulus choice). The four roots are 321301, 1315203121, 43092132763681, 11296277720784856801 (all below 2^64). These finite examples are illustrative, not asymptotic proof and not examples with Y=B².
* 36 independent full coefficient/integer resultant versus leading-band comparisons for q=5,7,11 and p=3,5,7,11,13,17; four direct actual mod-8 norm checks at q=5,7.
* At hard n=321301²=103234332601 (beyond the finite prefix in #399), an explicit exponent-one band-two witness is p=34411444211, with G_n(-2)=(2^n+1)/3=19217153973 mod p and Euler character -1. Trial division proves both q and p prime; this is an actual discriminant witness outside the small escape pool, not evidence for universal existence or priority on degree coverage.
* The initial k=120, B=13, Y=23 test interval had no found admissible prime (modulus bit length 61); replaced by k=126 as a finite control. This does not contradict the sufficiently-large theorem.

No full huge integer norms computed. The mathematical proof is separate from the finite controls. The uniform theorem is an external published input; the full proof and local-field/resultant bridge are not formalized. Lean 4.36.0 now contains `Yamamura.Research.AdaptiveBandEscape`: kernel-reduced exact arithmetic for the explicit band-two witness (`n=321301²`, band position, modular inverse, `G_n(-2)` residue, and Euler nonresidue at `p=34411444211`) plus exact endpoints, lengths, and quadratic cell-budget inequalities for the four finite adaptive-cell controls. The adaptive-cell existence proof in general, distinct-factor degree-sum bound, finite-field resultant bridge, primality certificates, and analytic input remain unformalized. PASS exact checker (34 compressed factor checks, 36 direct full coefficient/resultant checks, 4 direct mod-8 norms); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). No fixed Target/Result/graph/STATUS/route/workflow/verifier edits. Draft PR per AGENTS.md. First remaining formal goal: verify the adaptive cell count and the actual distinct-factor degree sum bound, then connect to the finite-field resultant and the analytic input. Replay:
    python3 Yamamura/Research/check_adaptive_band_escape.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

First mathematical gap: prove a witness above the improved growing cutoff for EACH fixed degree, or force some odd global layer count in #397 by additional actual arithmetic. Neither the all-even case nor the large-prime cancellation case is excluded. #396 and #397 remain conditional inputs at their stated verification levels. No complete proof, no new universally excluded degrees, and no claim to have audited every source diff of the related PRs.

## Lean verification status

`Yamamura.Research.AdaptiveBandEscape` now compiles under Lean 4.36 and is kernel-checked: the exact witness control n=321301² with band-two prime 34411444211 — inverse certificate, G_n residue, and Euler nonresidue — plus adaptive-cell length arithmetic. Registered as graph node `adaptive-band-escape-input`. Adaptive cell count, distinct-factor degree budget, the Thorner–Zaman application, and the actual norm residue bridge remain unformalized.
