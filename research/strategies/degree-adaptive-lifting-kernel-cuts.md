# Degree-adaptive lifting congruences on actual odd-kernel cuts

Refs #1 (target/exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7550198694), #253/#254/#305/#315/#373/#391/#396/#397. Primary role: mathematical research. Main base 00c744462ecc6345bdaab4d24841d3acf07b9029; latest metadata checked through #401. Credit #253 for the coset capacity and #305/#315 for the prime-square and prime-power lifting obstructions. The delta is a conductor-dependent optimized lifting budget in arbitrary composite square degrees, followed by an aggregate complementary-cut obstruction on the actual squarefree kernel, including a large-prime-only version after local stripping. No claim of universal nonvanishing or newly solved degree beyond the current frontier.

## 1. Definitions and exact statement

Let n=s^2>1 be odd, L=lcm(1,...,n), A=L F_n and D={d>1:d|n}. The actual positive integer norm is R_d=Res(Phi_d,A). Write K(C)=sf(product_(d in C) R_d), where sf is the positive squarefree kernel (odd valuation support), not the radical. For any prime set P, write K_P(C) for the product of primes in P with odd valuation in that actual product. This equals the corresponding restriction of sf(E_C) for the exact Smith maximum-cut integer E_C of #397. The discriminant squareclass is [product R_d] because n and L^(n-1) are squares and the sign is positive.

Fix an odd prime q|n, a conductor d divisible by q, and put j=v_q(d),
    b_q(d)=max({v_q(l-1): l prime, l|d, l!=q} union {0}),
    T_q(n,d)=max{u+b: u,b nonnegative integers, b<=b_q(d),
                         q^u(q^u+1)q^b <= n}.
The maximum exists (u=b=0 is allowed). Let h_q be the odd part of q-1. For each t>=1 define the upper block
    B_(q,t)={d in D:q|d and v_q(d)>=T_q(n,d)+t}.
One may take any nonempty subcollection B of this block, with A_block=D minus B.

**Theorem.** If p!=q has odd valuation in any R_d with d in B, then
    p^h_q=1 mod q^t.
Consequently for every prime set P not containing q, if all total actual valuations at primes of P are even, then
    K_P(A_block)^h_q=1 mod q^t.                       (1)
In particular if K_{p>n}(A_block)^h_q != 1 mod q^t, an odd total valuation prime p>n exists, regardless of the behavior of the local witnesses at smaller primes. If K_{p!=q}(A_block)^h_q != 1 mod q^t, some p!=q has odd total valuation. This is an unconditional sufficient discriminant witness theorem, requiring only the complementary actual block and not the upper norms.

For multiple q one can take B contained in the intersection of their upper blocks and use all corresponding congruences (with prime set P avoiding each modulus prime). The same conclusion holds for each nested cut individually. A nonquadratic condition at q^t is on the canonical positive squarefree integer kernel, not a character on rational squareclasses; it cannot be evaluated on E_C itself without removing square factors. No higher-character multiplicativity on squareclasses is assumed.

## 2. Proof of the support bound, including ramified small primes

The following is the #253 coset argument, reproduced to identify precisely the hypotheses used. A mod 2 is a monomial (only the largest 2-power denominator contributes), so all R_d are odd. Consider an odd p!=q with v_p(R_d) odd. Put d0=d/p^v_p(d). Since q|d0, d0>1. All primes over p in Q(zeta_d) have residue degree f=ord_d0(p); hence f divides v_p(R_d) and f is odd. The reduction of Phi_d has roots of exact order d0, so at least one such root z is a zero of A mod p.

Set B0=ord_rad(d0)(p), c=gcd(d0,p^B0-1), J=d0/c. Odd-prime LTE at every prime dividing d0 gives f=B0 J, and ord_c(p)=B0. In particular rad(d0)|c, and y=z^J has degree B0 and order c>1.

We need J(J+1)B0<=n. If p<=n, write e=floor(log_p n), m=floor(n/p^e), 1<=m<p. The normalized reduction of A is a nonzero scalar times H_m(X)^(p^e), where H_m=sum_(i=1)^m X^i/i. Since z!=0, its degree f is at most m-1 (the weaker f<=m suffices). Thus J+1<=m+1<=p<=p^e, giving the desired bound. This argument did not require p prime to n or d, only the tame d0>1.

If p>n, then d0=d and A is a unit multiple of F_n modulo p. The relative Frobenius orbit of z over F_(p^B0) has size J and fills the coset X^J=y; all its elements are zeros of F_n. Put M=n/J. Group F_n by exponent mod J:
    B_r(Y)=sum_(i=0)^(M-1) Y^i/(Ji+r) for 1<=r<J,
    B_J(Y)=Y^(-1)+sum_(i=0)^(M-1)Y^i/(Ji+J).
All B_r(y)=0 by independence of the J coset powers. With D0=J Y d/dY and S=1+Y+...+Y^(M-1), the identity (D0+r)B_r=S holds also for r=J. Let w_r=(-1)^(r-1) binom(J-1,r-1), C=sum_r w_r B_r. For k>=0 iteration gives
    D0^k B_r=(-r)^k B_r+sum_(i=0)^(k-1)(-r)^i D0^(k-1-i) S.
Since sum_r w_r(-r)^i=0 for i<J-1 and S(y)=0, D0^k C(y)=0 for every 0<=k<=J. The polynomial Y C has degree at most M and constant term (-1)^(J-1), so is nonzero. At the nonzero y these Euler derivative vanishings imply multiplicity at least J+1, because p>n and J+1<=n (c>1). All B0 conjugates of y have this multiplicity. Therefore (J+1)B0<=M, as required. No analytic prime distribution result is used.

## 3. Optimize the conductor lifting budget and prove the cut obstruction

Let u=v_q(J), b=v_q(B0). Since B0 divides lcm_(l|rad(d0))(l-1), b<=b_q(d), including when p divides d. The support bound implies
    q^u(q^u+1)q^b <= J(J+1)B0 <= n.
Therefore v_q(f)=u+b<=T_q(n,d). If w=v_q(p^ord_q(p)-1), then LTE gives
    ord_(q^j)(p)=ord_q(p)*q^max(0,j-w).
Since this order divides f, j-w<=T_q(n,d). For d in B_(q,t) we obtain w>=t. Also ord_q(p) is odd (it divides f), hence divides h_q. As h_q/ord_q(p) is prime to q, LTE yields v_q(p^h_q-1)=w>=t. This proves the support theorem.

If all total valuations at primes of P are even, their parities in the two complementary actual blocks agree separately at every p in P. Thus K_P(A_block)=K_P(B), as integers, not just as residue classes. Every prime factor of the latter satisfies p^h_q=1 mod q^t. Multiplication proves (1). Taking the contrapositive proves existence of an odd total valuation at some prime in P. In particular the large-prime-only test supplies a p>n, which is outside the small-band range and witnesses nonsquareness in Q_p. The theorem does not rely on a single global maximum cut being optimal at all p.

For pure prime powers n=q^(2a), b_q(d)=0 and T=a-1: the inequality q^u(q^u+1)<=q^(2a) holds for u=a-1 and fails for u=a. Thus the congruence condition covers nested upper blocks, with t up to a+1, recovering #305 at a=1 and using the staircase support of #315 for larger a. If q is the largest prime divisor of n, then b_q(d)=0 and T is the largest u with q^u<s. For arbitrary q the optimized budget is needed: other primes l with q|l-1 can contribute to B0. One cannot silently assume v_q(B0)=0.

## 4. Connection to the exact local and global calculations

For each odd p<=n, #396/#391 provide conductor-level tame and wild valuation parity from the actual root evaluations. Thus the small-prime factors of K(C) can be stripped exactly; p=2 never occurs. Equivalently, from the actual E_C of #397,
    K_{p>n}(C)=sf(E_C)/product_(p<=n, v_p(E_C) odd) p.
The parity of v_p(E_C) equals the parity of the sum of the actual conductor valuations, so either method of local stripping gives the same result. Equation (1) applies to that residual integer. It does not assert that it is computationally cheap to obtain sf(E_C), or that E_C is itself squarefree. It uses the true integral norms and does not replace them by a model or by the auxiliary Phi_(2d)(2).

## 5. Exact controls and a residual hard degree

The companion checker uses actual integer resultants after reducing A modulo p^2 and grouping powers modulo d. It independently checks all potentially odd residue-degree conductors in the following controls (every even residue degree gives even valuation). No use of the new upper-block support test is made to skip an odd-degree conductor.

* n=81, p=1039, q=3, t=2: p=4 mod9, hence outside the required subgroup although p=1 mod3. Upper block {27,81}; R_3 mod p^2=982p, all other factors units. This is a strict higher-order control (not a hard-quarter degree).
* n=13689=117^2, p=91099, q=13, t=1: p has order 4 modulo 13, so every conductor divisible by 13 has even valuation. R_9 mod p^2=29093p; R_3,R_27,R_81 are units. The total valuation is odd. This is a hard composite square already inside earlier certified ranges, not new degree coverage.
* Actual hard s=85293=3^8*13, n=7274895849, k=32, above the #399 bounded root frontier. The budget T_3=10 for the three upper conductors with exponent 16; B_(3,6)={43046721,559607373,7274895849}. Under full squareness, the large-prime squarefree kernel of the complementary 47 conductors must be 1 mod 729. (There are (16+1)*(2+1)-1=50 conductors in total.) This is a concrete constraint on a residual degree; its kernel is not computed and the degree is not claimed solved.
* At n=41553^2, q=3, d=n, b_q(d)=2: the exact budget gives T=10 rather than the naive floor(log_3(s-1))+b=11.

## 6. Remaining obligation and verification

The cut congruences are additional necessary conditions under full squareness, with a sufficient witness if violated. They do not force a violation: a trivial kernel or one supported entirely on the allowed subgroups is still possible. The new criterion is neither a universal prime existence proof nor an unconditional exclusion of a new degree beyond #399. The remaining mathematical obligation is to prove that, for every remaining hard square, some such cut violates a congruence or another actual local witness exists. In particular all-even rows and split primes satisfying the lifting conditions remain unresolved. No density or auxiliary primitive-divisor claim is substituted for this step.

Independent exact Python 3.13.5 / SymPy 1.14.0 checker PASS: two actual full odd-residue-degree row controls, one genuinely residual upper-block arithmetic check, one optimized-budget check. The actual higher-order check is at n=81, not a new hard degree. An exploratory exact R_169 calculation at n=28561 timed out; it is not used. Lean 4.36.0 now compiles `Yamamura.Research.DegreeAdaptiveLiftingKernelCuts`: kernel-checked finite product-of-powers closure plus exact hard/residual degree dimensions, modular residual dimensions, and replay dimensions. Coset capacity, LTE lifting depths, q-adic congruences, actual squarefree-kernel bridge, and concrete norm valuation applications remain unformalized. Local verification: PASS exact Python/SymPy checker (actual controls at `n=81` and hard `n=13689`, residual `s=85293` mod-729 cut, optimized-budget check); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. Draft per AGENTS.md.

First formal goal: compile the elementary module, then formalize the residue-degree and LTE support bound, the integer kernel cut, and its connection to the actual discriminant. Next commands:
    python3 Yamamura/Research/check_degree_adaptive_lifting_kernel_cuts.py
    lake exe cache get
    lake env lean Yamamura/Research/DegreeAdaptiveLiftingKernelCuts.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

No Target/Result/graph/STATUS/route/workflow/verifier changes.

## 7. Concurrent review through #416 (after opening #417)

#413 and #414 were submitted concurrently, after the initial research snapshot through #401. Credit both: #413 independently derives the same conductor-specific lifting bound and complementary kernel congruence, with an additional CRT budget; #414 independently derives the same upper-block mechanism with an order-sensitive refinement. In fact the optimized T_q here equals #413's U: at fixed v=u+b, the smallest admissible u is max(v-b_q(d),0), and the budget is exactly q^v(q^u+1)<=n. Thus this is independent corroboration, not a stronger theorem than #413 or a priority claim. #402–#405/#408–#410/#416 independently provide sharper alternating invariant-factor compression; any of their exact squareclass representatives may replace E_C in the stripping formula. #407 records a strengthened local escape barrier, and #406/#411/#412/#415 develop large-prime collision constraints. None supplies a universal witness. The distinct evidence here is the exact n=13689,p=91099 row replay and explicit mod-729 cut at residual s=85293 (no nonmembership proved). The PR should remain a draft research record or be consolidated rather than counted as discharging an additional proof obligation.

## Lean verification status

`Yamamura.Research.DegreeAdaptiveLiftingKernelCuts` now compiles under Lean 4.36 and is kernel-checked: multiplicative closure `(∏ aᵢ)^h = 1` of the cut kernel in a commutative monoid, hard and residual degree dimensions, and the exact mod-729 residual dimensions. Registered as graph node `degree-adaptive-lifting-input`. Coset capacity, LTE, and the actual kernel bridge remain unformalized.
