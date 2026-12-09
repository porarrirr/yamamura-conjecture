# Quotient-signature collision mass for the actual harmonic norm factors

Refs #1 (target/exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7550434791), #202/#248/#283/#354/#368/#372/#378/#384/#387/#388/#391/#392/#396/#397/#402/#404/#406/#411/#412/#413/#414/#417/#420/#421. Primary role: mathematical research. Credit #411 for the half-fibre product identity and Band-1 mass bound, #412 for character-span/private-prime rank bounds, #376/#395 for the edge and feasible-row constraints, #373/#397/#402 for the actual tensor and squareclass compression. Distinct delta: delete an entire subspace of prime *signatures* before obtaining the simultaneous mass bound, including when deleted primes have nonzero Band-1 signatures. Correct the signatures for all stripped small-prime valuations, so the unconditional result need not restrict to their common parity kernel. This is a stricter necessary condition on actual collision mass, not a universal prime-selection theorem or a stronger claim than exact full row feasibility.

## 1. Actual input and exact residual signs

Fix odd square n=s^2>1, L=lcm(1,...,n), A=L F_n, D={d>1:d|n}, R_d=Res(Phi_d,A)>0. Nonvanishing follows from the leading mod-2 monomial. F_n'=G_n, so disc(F_n)=n L^(1-n) prod_d R_d; the prefactor is a rational square.

Choose an integer X>=2 (especially X=n), and a finite list of distinct odd probe primes t<=X. Let E=F_2^T, and for a prime ell>X let sigma(ell) be its vector of quadratic characters (a nonsquare is bit 1). Extend sigma additively to positive integers prime to the probes. Define, on the ACTUAL factors,
    a_ell(x) = sum_d x_d v_ell(R_d) mod 2,  x in F_2^D,
    D_x = product_(ell>X) ell^a_ell(x).
Let rho(x)=sigma(D_x). These residual signs do not require factoring above X: for a probe t, the sign of D_{e_d} is
    ( (R_d/t^v_t(R_d)) / t ) * product_(p<=X,p!=t) (p/t)^v_p(R_d),
where parentheses are Legendre symbols. Inverse signs equal signs; the t-adic valuation was stripped. At X=n these are computable from exact local conductor valuations and unit characters (#391/#396, including wild shells); one must not ignore the correction by other small primes. Equivalently use any exact squareclass representative, e.g. #402's alternating Smith integer for the corresponding block. This equivalence uses equality of actual squareclasses, not replacing the harmonic norms by arbitrary integers. In particular if every small valuation of x is even, its usual normalized unit signature equals rho(x).

Let C be ANY finite set of primes >X containing every prime with odd valuation in at least two different R_d. E.g. use the primes dividing some actual cross-gcd gcd(R_d,R_e) or exact common-zero Smith tensor index Z_de. Refine using actual odd valuations and support constraints (#253/#373/#413/#421) only when sound. This set can be expensive to compute; the theorem does not provide a uniform bound on it.

## 2. Quotient mass theorem (unconditional)

For ANY linear subspace H<=E define
    W=im(rho), r_H=dim(W)-dim(W intersect H),
    D_(x,H)=product_(ell>X, sigma(ell) notin H) ell^a_ell(x),
    C_H=product_(ell in C, sigma(ell) notin H) ell.
Let V_H be a linear subspace of F_2^D mapping isomorphically onto (W+H)/H under rho followed by projection. For every nonzero v in (W+H)/H, let L_H(v) be any positive lower bound for a positive squarefree X-rough integer whose prime factors have signatures outside H and whose total signature modulo H equals v. (One can simply take the least prime >X, or compute a stronger finite congruence lower bound.) If no such integer exists the corresponding actual v is impossible.

Let P_H be the product of all primes ell>X outside C with sigma(ell) notin H and odd *total* valuation in prod R_d. If r_H>0, then
    (C_H P_H)^(2^(r_H-1)) >= product_(0!=v in (W+H)/H) L_H(v).       (1)
In particular a strict violation with P_H replaced by 1 forces an actual prime ell>X outside C at which v_ell(disc(F_n)) is odd. This does not require all small-prime local classes to be square. At X=n, it is an above-degree witness criterion. The inequality holds simultaneously for every H, not just for H=0.

Proof. By unique factorization, sigma(D_x)-sigma(D_(x,H)) belongs to H. Thus the quotient signature of D_(x,H) equals that of rho(x). On V_H the nonzero x give every nonzero quotient signature exactly once; in particular D_(x,H)>1. For each prime outside H, the functional a_ell restricted to V_H either vanishes or takes value 1 at exactly 2^(r_H-1) vectors. Hence
    product_(0!=x in V_H) D_(x,H)
     = (product_(ell>X, sigma(ell) notin H, a_ell|V_H != 0) ell)^(2^(r_H-1)).
If a detected ell lies outside C, precisely one actual conductor has odd valuation (at least one since a_ell is nonzero); it is a genuine total odd-valuation prime. Every detected prime therefore divides C_H P_H, and the product of the lower bounds gives (1). QED.

Even when the total character rank is only one, H=0 deletes ALL primes with trivial probe signature from the mass upper bound. More generally, a set of many large eligible primes whose signatures span H costs only dim(W intersect H) dimensions, rather than the number of removed primes. This also gives the bound obtained by deleting a set of individual primes, but can delete arbitrarily many additional primes simultaneously. The strictness is in the arithmetic upper bound: the actual common odd prime 2179 in Section 4 is removed at no rank cost. There is no claim of a new solved hard degree from this control. The trivial-sign case r_H=0 imposes no lower bound.

## 3. Band-1 lower bound after deleting a subspace (conditional)

Take X=n and include every odd prime t in (n/2,n) as a probe, with beta:E -> F_2^{Band1} the projection onto these coordinates. Restrict the conductor-coordinate space to any subspace U with beta rho(U)=0, put W= rho(U), r=dim W, and set
    k_H = r - dim(W intersect H) - dim(beta(H)).
For k_H>=1, under RH for zeta and GRH for the modified primitive real quadratic characters described below,
    log(C_H P_H) >= (2-2^(1-k_H)) (c_1 sqrt(n) - O(1)),
    c_1 = 0.292162488880... (the Band-1 constant in #301).          (2)
The O(1) is absolute, as in #301. In particular H contained in ker beta costs only the dimension of W intersect H; for general H the additional loss is at most dim beta(H), not the number of removed primes. Since W is contained in ker beta, the total loss is at most dim H.

Proof: choose a section V of U mapping isomorphically to (W+H)/H. Define T_H(x)=sigma(D_(x,H)), a linear map. Since rho(x)-T_H(x) is in H and beta rho(x)=0, beta T_H(V) is contained in beta(H). Its kernel V' has dimension at least k_H. Choose a k_H-dimensional subspace therein. On it the quotient signature is still injective. Every nonzero x therefore has positive squarefree D_(x,H)>1, all factors >n, and character +1 at every Band-1 prime. Apply #301 Section 2's auxiliary assertion (which is for ANY positive squarefree D>1, not only actual U): its primitive quadratic conductor Q satisfies log Q >= c_1 sqrt(n)-O(1), using RH for zeta and GRH for this character. As Q<=4D, the same estimate holds for log D. Apply the half-fibre product argument of Section 2 on this k_H-dimensional space. QED.

For example U can be the common kernel of all small valuation rows as in #411: at Band 1, A reduces to c X^p, so every actual norm is a unit square (its degree phi(d) is even, its root product is 1). Removing even valuations at other small primes does not affect this. The new theorem also permits larger U defined directly by the corrected residual signatures. Crucially the GRH hypothesis in (2) concerns every nontrivial modified kernel in the chosen section, not just the original block kernels. No GRH claim is needed for (1).

The full collision mass bound from #411 is recovered by allowing all eligible primes and using a zero subspace deletion or no filtering. Our filtered version can be strictly smaller even for H=0, and allows the family of additional H-dependent cofactor tests. It is not an upper bound on actual collision mass. Combining the lifting-congruence restrictions of #413/#414/#421 with suitable probe coordinates may make large classes of eligible primes irrelevant; an actual mass bound for the remaining primes is still required.

## 4. Independent exact checks

Python 3.13.5 / SymPy 1.14.0, check_quotient_signature_collision.py:
* Hard n=49: exact integral cyclotomic resultants, independent full resultant product, all primes <=49 are units in both norms, rank two on probes 11 and 19, both actual norms coprime. Actual known odd private prime 88725463 has valuations (1,0). The full small-prime signature span of this prime has zero intersection with W and nonzero Band-1 projection, hence r_H=2 and k_H=1. Direct division of the actual R_7 by this prime independently checks the character update. Credit #406/#411 for earlier n=49 controls; no new degree coverage claimed.
* n=1089=33^2 (NOT in the hard quarter), cutoff X=11: all actual norms units at all primes <=11, verified by direct full-degree modular resultants versus compressed resultants. Probes 7,11 give rank two. Prime 2179>n has exactly two singular split roots, of orders 33 and 1089, by independent full Horner census of all 1088 nonidentity roots. Their first lift digits are 1441 and 1965, respectively (stationary Taylor evaluation modulo 2179^2), proving v_2179(R_33)=v_2179(R_1089)=1 and all other actual valuations zero. Credit #62 for earlier discovery. Since (2179/7)=(2179/11)=+1, 2179 belongs to C but is removed from C_{H=0}, at zero rank cost. The least positive squarefree 11-rough integers for the three nontrivial signatures are 13,29,31. Thus under total squareness the filtered C_0^2 must be >=11687; the unfiltered C contains a factor 2179 which contributes nothing to this lower bound. This is strict actual deletion of a common prime, not a new witness or a computation of all collision primes.
* 2000 independent finite binary-space projection, section, half-fibre and band-restriction checks. These are algebra controls, not models substituted for actual harmonic norm values.

Lean 4.36.0 now contains `Yamamura.Research.QuotientSignatureCollision`: kernel-reduced modular character values, root-of-unity order data, the neutral signature of the common prime `2179`, the three least-signature character values, and the logical filtered-mass endgame. The finite-dimensional quotient section, half-fibre identity, resultant/norm bridge, exact lift-digit calculations, and conditional explicit formula remain unformalized. The checker was made compatible with Python 3.9 by replacing `int.bit_count` with an equivalent count. Local verification: PASS standalone checker (including 2000 binary-space controls); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). First formal goal remains the finite-dimensional quotient section and half-fibre identity, then residual Legendre correction and actual tensor support; (2) additionally needs the conditional explicit formula from #301. Next commands:
    python3 Yamamura/Research/check_quotient_signature_collision.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## 5. Remaining universal obstruction

No universal nonsquareness, new hard degree beyond #399, or closed proof-graph obligation is asserted. To finish the target with this route one must force a positive residual quotient rank and a violated filtered collision budget for EVERY remaining hard square (or prove an independent witness). If all actual residual signs vanish, (1) is vacuous; rank zero cannot be declared impossible by the finite-prime escape results. Even nonzero rank does not bound the actual eligible mass. The exact local squareclass formulas of #396 do not by themselves prove either missing assertion. No Target/Result/graph/STATUS/route/workflow/verifier edits.

## Lean verification status

`Yamamura.Research.QuotientSignatureCollision` now compiles under Lean 4.36 and is kernel-checked: kernel-reduced Euler-power certificates — the shared prime 2179 has neutral signature at probes 7 and 11, the three least 11-rough integers carry nonzero signatures `(3,2,1)` with filtered product 11687, and both stationary roots have certified exact orders modulo 2179 (non-collapse at every proper divisor). Registered as graph node `quotient-signature-collision-input`. Quotient rank positivity, filtered collision budgets, and Band-1-preserving section bridges remain unformalized.
