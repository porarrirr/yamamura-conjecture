# Joint rough-kernel compatibility under actual Smith collision budgets

Refs #1 (target/exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7550686045), #235/#373/#395/#396/#397/#402/#411/#412/#415/#421/#423/#424/#425/#427/#428/#429. Primary role: mathematical research. Reviewed latest PR metadata through #429. Credit #411 for the half-fibre product identity and its independent rough-integer minima, #423 for the complementary label-specific collision budget and #395 for the exact feasible-row approach. The new contribution is the simultaneous **multiplicative compatibility** of all lower kernel bounds via a finite signature-group minimization on the pairwise coprime row-class products. No claim of dominance over complete factored actual-row data, and no universal positivity claim.

## 1. Actual squareclasses and corrected signatures

Fix an odd square n=s^2>1, D={d>1:d|n}, L=lcm(1,...,n), A=L F_n, R_d=Res(Phi_d,A)>0 and C_d=Z[X]/(Phi_d,A). The positive norms are nonzero: A mod 2 is a monomial with odd coefficient (the unique largest power-of-two denominator) and Phi_d has constant coefficient 1. Complex roots occur in conjugate pairs. Since F_n'=G_n=(X^n-1)/(X-1), the resultant/discriminant identity gives disc(F_n)=n*prod R_d/L^(n-1), with positive sign because n=1 mod 8. Thus its rational squareclass is that of the actual product.

Let V=F_2^D, t=the all-one vector, R(x)=prod R_d^(x_d), and choose an integer cutoff B>=2 (in particular B=n). Define S(x)=prod_{p<=B} p^(v_p(R(x)) mod 2) and K(x)=sf(R(x))/S(x), the positive canonical squarefree kernel supported on primes >B. Put W=K(t). If W>1, some p>B has odd valuation in the actual discriminant; if all primes <=n are locally square, a nontrivial full kernel necessarily lies above n. These are statements about the actual integral norms.

Choose any set of odd probe primes l<=B, optionally including both mod-8 unit bits at 2. Let G be the corresponding finite elementary abelian 2-group, additively written; sigma(k) is the vector of Legendre bits and mod-8 bits of a positive B-rough integer k (no prime <=B divides it). The signature of K(x) is computable from actual local data: writing R(x)=S(x)K(x)u^2, at odd l divide the normalized unit of R(x) by the l-free part of S(x) and take its character. At 2, all actual R_d are odd, so use R(x)/S(x) modulo 8, where division means inversion of the odd unit. This removes the small-prime valuation corrections, and sigma(K(x)) is linear in x. #396/#391 give paper-level all-depth local inputs; this theorem does not require their not-yet-formalized bridge if the actual R_d are used directly.

## 2. Joint kernel compatibility theorem (unconditional)

For any finite-dimensional subspace U of V, put m_p(x)=v_p(R(x)) mod 2, for p>B. For every nonzero alpha in U*, define the *actual* class product

    Q_alpha = prod_{p>B : m_p|_U=alpha} p.

These are pairwise coprime positive squarefree B-rough integers, with empty product 1. For every x in U and P_U=prod_{alpha!=0} Q_alpha,

    K(x) = prod_{alpha(x)=1} Q_alpha,
    P_U = lcm(K(x): x in a basis of U),
    sigma(K(x)) = sum_{alpha(x)=1} sigma(Q_alpha).

The identities hold primewise. In particular prod_{x!=0} K(x)=P_U^(2^(r-1)) for r=dim U>=1 (#411).

**Theorem A (joint lower bound).** Let m_alpha(g) be any rigorous lower bound for every possible Q_alpha with signature g, possibly depending on a sound arithmetic or collision restriction. If a signature is impossible, use infinity. Then

    P_U >= min_{(g_alpha)} prod_{alpha!=0} m_alpha(g_alpha),

where the minimum is over assignments satisfying sum_{alpha(x)=1}g_alpha=sigma(K(x)) for a basis of U. These equations automatically hold for all x. If actual upper bounds or divisibility constraints on class products are known, impose them in the definition of m_alpha. If all assignments are impossible, the assumed upper bounds/restrictions are inconsistent with the actual norms. Moreover the true Q_alpha must be pairwise coprime; insisting on compatible representatives gives a further sound strengthening. The theorem follows by substituting the actual tuple into the minimization. In the unrestricted case one can take m(g) to be the least positive B-rough integer with the stated signature, using only gcd and modular arithmetic; the minimum is squarefree (remove any square divisor without changing its signature). No factoring of the actual norms is required for this lower-bound calculation.

If L_x are lower bounds for K(x) and P_U<=T is hypothesized, every alpha has the additional finite cap

    Q_alpha <= floor(T/L_x) whenever alpha(x)=0, x!=0.

Indeed Q_alpha K(x) divides P_U. Thus for r>=2 all class products can be searched in finite ranges much shorter than the individual K(x) range. A minimum from these truncated tables either contradicts P_U<=T or bounds it from below; if P_U>T the same lower bound holds whenever it is <=T.

For rank two write a=Q_(1,0), b=Q_(0,1), c=Q_(1,1). With x,y a basis,

    K(x)=a*c, K(y)=b*c, K(x+y)=a*b, P_U=a*b*c.
    (a*c)(b*c)(a*b)=P_U^2.

If g1=sigma(K(x)), g2=sigma(K(y)), then for any tau=sigma(c), sigma(a)=g1+tau and sigma(b)=g2+tau. Consequently

    P_U >= min_tau m_a(g1+tau) m_b(g2+tau) m_c(tau).

Under P_U<=T the respective caps are floor(T/L_y), floor(T/L_x), floor(T/L_(x+y)). This is not the independent lower-bound inequality P_U^2>=L_x L_y L_(x+y). It retains the fact that the three integers must be realized by the *same* pairwise-coprime prime-class products. When m are exact unrestricted minima the joint relaxation dominates the independent exact-minima bound, because each candidate pairwise product has its required signature; if the class minima are pairwise coprime, the relaxed minimum is attainable by a squarefree tuple. Otherwise it can be strengthened by searching compatible representatives. This theorem applies at each prescribed n, not a density statement.

## 3. From joint feasibility to above-degree odd witnesses

For a cut x, let J_x be an exact positive squareclass representative for prod_{d in x}R_d (e.g. #397 energy or #402 alternating Smith representative, with J_empty=1). Let Z_de=|C_d tensor C_e|. A valid collision budget is

    C_x = strip_{<=B}(gcd(J_x,J_(x+t), lcm_{d in x,e notin x} Z_de)).

Here strip removes all prime powers <=B, and the empty lcm is 1. If a prime p>B has m_p(x)=1 and m_p(t)=0, then both cut blocks have odd valuation, so p divides their exact representatives, and some d,e on opposite sides have odd valuations. Their p-primary groups are nontrivial, hence their tensor is nontrivial. Thus p|C_x. Any independently proved sound smaller common-prime budget can replace C_x. This uses actual cyclotomic groups, not an abstract norm surrogate.

For U containing t, if alpha(t)=0 set

    C_alpha=gcd_{x in U, alpha(x)=1} C_x.

Then Q_alpha|C_alpha, since each of its primes has even total valuation and odd cut parity at every such x. If alpha(t)=1 it contributes to the actual odd-total radical W. In fact

    W=prod_{alpha(t)=1}Q_alpha,  P_U divides W * lcm_{alpha(t)=0,alpha!=0} C_alpha.

This label-specific constraint credits #423. More generally without t in U, partition primes in P_U by total parity: each even-total prime lies in the appropriate C_alpha and each odd-total prime divides W. Hence the same divisibility P_U|W*C holds with C the lcm of all nonzero label budgets in U. Combining with Theorem A gives W>=ceil(Lambda_U/C) for any rigorous joint lower bound Lambda_U. Under W<=w and t in U the sharper simultaneous test imposes Q_alpha|C_alpha on even-total labels and prod_{alpha(t)=1}Q_alpha<=w on odd-total labels. No feasible joint tuple implies W>w. In particular set B=n,w=1 to force an actual above-degree odd-valuation prime even when every small-prime local test of the full product is square. This conclusion is a genuine sufficient criterion; no uniform violation for every residual n is established.

The difference from independent cut minima is important: one cannot choose different shared factors for each cut and then count them as if they were compatible. The joint signature-group minimization and coprimality enforce that compatibility without enumerating actual prime factors. #395's exact factored row feasibility remains stronger than these relaxed budgets.

## 4. Strict actual control at hard n=49 (already known degree)

Independent exact integer resultants and multiplication-matrix Bareiss determinants agree: R_7 has 427 bits, R_49 has 2998 bits, both coprime to the primorial through 49 and gcd(R_7,R_49)=1. With B=49 and probes at every prime <=49, both norms are 1 mod8. Their negative odd-prime character sets are respectively {11,23} and {11,19}; their product has negative set {19,23}. All small valuation corrections are zero.

Exhausting positive rough integers of the appropriate signatures gives the three individual exact minima

    L_x=1539841, L_y=2189041, L_(x+y)=1515721.

The independent half-fibre lower bound is ceil(sqrt(L_x L_y L_(x+y)))=2260343908. Assume P_U<=10^11. The rank-two cap theorem gives caps 45682,64941,65975 for a,b,c. Exact enumeration of rough integers through each cap gives 6141,8620,8758 distinct signatures respectively. Minimizing over the common signature tau gives

    P_U >= 71808025559,

about 31.77 times the independent bound using the same full signatures. If P_U>10^11 the conclusion holds automatically. The minimizing relaxed triple (12191,191,30839) is pairwise coprime and squarefree, and has the requisite signatures. It is a candidate tuple for the relaxation, NOT claimed to consist of actual factors of R_7,R_49. Thus the improvement is strict on actual harmonic signature data, not just an artificial matrix.

Separate control uses only probes <=17 while still stripping all primes <=49: both actual kernels have the same nontrivial signature (negative only at 11, 1 mod8), so the full product is locally square at all probes. The least two distinct rough integers for that signature are 7081 and 11041, coprime. The actual norm gcd is 1, so both nontrivial kernels are coprime and W=K(x)K(y). They cannot both attain the same individual minimum: W>=7081*11041=78181321 rather than the independent 50140561. This certifies above-degree witness mass using proper-block signatures that do not themselves detect the full product at the chosen probes. The full degree 49 and stronger bounds using more data were already known. No new solved-degree frontier, priority on n=49, or universal selector is claimed.

## 5. Verification and handoff

Local Python/SymPy 1.14.0: PASS exact two harmonic resultants independently compared with Bareiss determinants, complete local sign checks, exact independent minima, joint cap/candidate enumeration, and partial-probe coprimality control. Checker is transcribed from executed source. No enormous general Smith matrices were computed. Lean 4.36.0 now compiles `Yamamura.Research.JointRoughKernelCompatibility`: kernel-checked rank-two product/cap inequalities plus exact hard-control dimensions, joint candidate factorization, and replay dimensions. Squarefree class products, finite-group signature compatibility, actual complementary tensor support, and actual norm bridge remain unformalized. Local verification: PASS exact Python/SymPy checker (independent harmonic resultants/Bareiss determinants, complete local signs, exact independent minima, joint cap/candidate enumeration, partial-probe coprimality); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (18254 build jobs plus kernel replay and audit). No formal promotion. Draft per AGENTS.md.

First remaining formal goal: formalize squarefree class products, actual complementary tensor support and finite group signature compatibility. First remaining mathematical goal: prove a joint budget violation for every residual hard degree, or independent nonsquareness when all proper-block signatures and odd-valuation rows vanish. The present theorem does not exclude the zero-signature all-even case or unlimited above-degree common support, and does not complete #396's pointwise selection obligation. No Target/Result/graph/STATUS/route/workflow/verifier changes.

Replay:
    python3 Yamamura/Research/check_joint_rough_kernel.py
    lake exe cache get
    lake env lean Yamamura/Research/JointRoughKernelCompatibility.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## Lean verification status

`Yamamura.Research.JointRoughKernelCompatibility` now compiles under Lean 4.36 and is kernel-checked: rank-two class product identity `(ac)(bc)(ab) = (abc)²`, independent and joint kernel bounds, class caps, and the strict n = 49 control dimensions (joint bound 31.77× the independent one). Registered as graph node `joint-rough-kernel-input`. Finite signatures, class products, and actual complementary tensor bridges remain unformalized.
