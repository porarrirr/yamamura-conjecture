# Ranked large-prime support and Smith-cut obstruction

Refs #1 (target/exploration, scope comment 7550139069), #202/#248/#283/#301/#323/#338/#342/#348/#365/#373/#376/#378/#384/#387/#388/#391/#392/#395/#396/#397. Latest PR metadata through #400. Mathematical research, paper theorem; no promotion to formal or linked status. Credit #301 for its conditional Band-1 analytic lower bound, #376/#395 for joint character constraints, #396 for exact local squareclasses, #397 for Smith tensor cut data, and #235 for private support. The distinct contribution is a simultaneous product budget across all nonzero blocks in an injective signature section, counting each large prime exactly half the time, rather than separately allowing that prime in every eligible cut.

## Exact unconditional theorem

Fix odd n=s^2>1, L=lcm(1,...,n), A=L F_n, D={d>1:d|n}. Use the actual integral norms R_d=Res(Phi_d,A)>0 and C_d=Z[zeta_d]/(A(zeta_d)); Z_de=|C_d tensor_Z C_e| as in #397. For x in V=F_2^D put R(x)=prod_d R_d^{x_d} and D_x=sf(R(x)), the positive squarefree kernel. The critical-product discriminant squareclass is [R(1)] because the degree and clearing-denominator factors are squares. For every prime p define b_p=(v_p(R_d) mod 2)_d.

Let K be the intersection of ker b_p over ALL p<=n (including 2). For odd primes t<=n let c_t=(bit of the Legendre symbol of the prime-free unit R_d/t^{v_t(R_d)})_d (the unit here is t-free). Define J:K -> F_2^{odd primes <=n} by x -> (c_t dot x)_t. On K this is exactly the signature of D_x: since R(x)=D_x h^2 and t does not divide D_x, its normalized unit has Legendre symbol (D_x/t). Every D_x for x in K is supported only on primes >n. The full conductor norm valuations and unit signs are the inputs from the local algorithms, not a surrogate cyclotomic sequence. At 2 only valuation parity is used; the extra two-adic unit tests can be applied separately.

Take any subspace U of K on which J is injective, of dimension r>0; for instance a section of J on K of dimension rank(J|K). Let T_U be the set of primes p>n for which b_p|U is nonzero and P_U=prod_{p in T_U}p. Then

    |T_U| >= r,
    prod_{0 != x in U} D_x = P_U^(2^(r-1)).                 (1)

For every nonzero x in U let M_x be any rigorous lower bound for D_x; e.g. n+1, or the least positive integer >1 coprime to every prime <=n satisfying the actual signature J(x). No squarefreeness need be imposed on that search relaxation. Then

    P_U >= (prod_{x != 0} M_x)^(1/2^(r-1)).                (2)

Suppose now, for contradiction, R(1) is square. Label each conductor by its coordinate functional l_d: U -> F_2. Define the eligible set T* of primes p>n for which some pair d != e has l_d != l_e, p|Z_de, and both ord_d(p) and ord_e(p) odd. Put Q_U=prod_{p in T*}p. The set can be enlarged soundly if exact indices are unavailable. Then

    P_U | Q_U,
    |T*| >= r,
    Q_U^(2^(r-1)) >= prod_{x != 0} M_x.                    (3)

In particular, writing Z_U=prod_{d<e, l_d != l_e} Z_de and Z_U^{>n} for its part supported on primes >n, the same inequality holds with rad(Z_U^{>n}), or more weakly Z_U^{>n}, in place of Q_U. The latter version requires only small-prime stripping, not complete factorization. One can also use gcd(R_d,R_e) in place of Z_de for this radical support test: their supports coincide. A strict violation of any bound in (3) proves nonsquareness of the true discriminant, not merely an auxiliary polynomial.

Proof: For p>n, v_p(D_x)=b_p dot x (in {0,1}); no other primes occur on K. Every nonzero linear functional on the r-dimensional space is 1 on exactly 2^(r-1) points, all nonzero. Multiply D_x over x!=0 to obtain (1). The restrictions b_p|U for p in T_U span U*: otherwise a nonzero x annihilates every such row, so D_x=1 and J(x)=0, contrary to injectivity. This gives the cardinality bound, and (2) follows by multiplication. Under R(1) square every b_p has even Hamming weight. If p in T_U choose x with b_p dot x=1. There is an odd-valuation conductor in the cut x_d=1 and another in x_e=0 (the latter has odd sum by even total parity). Thus l_d != l_e. Since p>n, it is unramified in both cyclotomic fields, so an odd norm valuation implies odd residue degree ord_d(p), respectively ord_e(p); this follows by summing ideal valuations times the residue degree. Both C_d,C_e have nonzero p-primary parts, hence their tensor has nonzero p-primary part: each contains a cyclic summand of order p^a or p^b with a,b>0, whose tensor has order p^min(a,b). Thus p|Z_de, and T_U subset T*. This proves (3). All arguments hold for actual n, including composite s; no independence assumption on conductor norms or distribution of moving primes is used.

An additional finite-matrix bound can be used before estimating weights. Form the matrix H with columns indexed by T*, entries chi_t(p) (binary Legendre symbols), and rows t in (n/2,n) prime. Every R_d is a nonzero square modulo these primes: A mod t is a nonzero scalar times X^t, and Phi_d has even degree and constant coefficient 1. Let B be the analogous matrix for all odd primes t<=n. Under full squareness the support vectors of D_x on T* give an injective map U -> ker H, and B maps this subspace onto J(U). Hence

    rank(B)-rank(H) >= r.

Here H is a row submatrix of B. In particular if |T*|=r then every eligible prime in T* must be a quadratic residue at every Band-1 prime. This is a restriction on a minimal support cancellation, not just on the product of its primes. The exact count and weight inequalities above are complementary to the joint character feasibility tests of #376/#395; no claim of priority on their linear algebra.

## Conditional analytic consequence

For all nonzero x in U, D_x is nonsquare and its primitive real quadratic character is +1 on all primes t in (n/2,n). The Band-1 smoothing lemma in #301, section 2, applies to every such D_x with q replaced by s (its analytic proof only uses the interval (s^2/2,s^2), not primality of s). Under RH for zeta and GRH for each of these actual primitive characters, it gives log conductor >= c_1 s-O(1), with c_1=0.292162488880... and absolute O(1); the conductor is at most 4 D_x. Thus log D_x >= c_1 s-O(1). Combining with (1)-(3) gives the simultaneous necessary budget under full squareness:

    log Q_U >= (2-2^(1-r)) (c_1 s-O(1)).

For rank 1 this is the single-block bound, while rank >=2 strictly improves the leading coefficient (1.5 c_1 at rank 2, approaching 2 c_1). Since U lies in the kernel of every small valuation row, there is no unknown small-prime support subtraction in this inequality. The factor 2-2^(1-r) is exact for the averaging argument. It is not valid to assume GRH alone bounds the actual large collision product from above. The analytic estimate is explicitly conditional, using #301's paper lemma; it is not newly formalized here.

## Independent arithmetic control and limits

At the already solved hard n=49, direct integer resultants and independently reduced resultants give positive actual R_7,R_49, all small valuation parities zero, and nonzero local unit rows at 11=(1,1),19=(0,1),23=(1,0). Thus K=U=F_2^2 has r=2. Exhaustively searching odd integers coprime to every prime <=49 and matching all odd-prime signatures gives rigorous minima 67999,170101,144589 for the three nonzero x. These happen to be squarefree. Formula (2) forces P_U>=40895199, strictly above every single-block minimum (max 170101). In this control gcd(R_7,R_49)=1; full squareness is already ruled out locally and by earlier research. This is an actual arithmetic control of the stricter simultaneous support bound, NOT a new solved degree or a claim of an actual strict separation from every existing complete criterion. The Python checker also independently tests the finite functional-count identity for r=1,...,9.

Remaining mathematical gap: force r>0 for every residual hard n with no full small-prime witness, and upper-bound the actual eligible large-prime collision mass below (3), or use a different universal argument. If r=0, all these bounds are vacuous. Large eligible support can satisfy all the inequalities even with r>0. Neither GRH nor (3) implies the needed upper bound. In particular this does not exclude all-even columns or D=1, prove a universal prime selector, or extend the degree frontier of #399. It removes no final graph obligation by itself. #323/#338/#342 remain relevant escape obstructions.

Verification: local Python 3 / SymPy 1.14.0 exact checker passed; direct-vs-reduced integer resultants, exhaustive rough-integer minima, and functional counts. The checker was made compatible with Python 3.9 by replacing `int.bit_count` with an equivalent count. Lean 4.36.0 now contains `Yamamura.Research.RankedLargePrimeSmithCut`: kernel-reduced exact Legendre signatures of the three rigorous rough-integer minima, their product, the consecutive-square gap certifying the ceil-root bound `40895199`, and direct finite functional-count controls. The general finite vector-space half-fibre product identity, exhaustive-minimality proof, and actual norm/Smith/local-character bridge remain unformalized. PASS exact checker; PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). First remaining formal goal is the finite vector-space half-fibre product identity, then the actual norm/Smith/local-character bridge. Next commands:

    python3 Yamamura/Research/check_ranked_large_prime_smith_cut.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Fixed Target, Result, proof graph, STATUS, route, workflow and verifier unchanged.

## Lean verification status

`Yamamura.Research.RankedLargePrimeSmithCut` now compiles under Lean 4.36 and is kernel-checked: exact Legendre signatures of the three nonzero-class rough-integer minima, their product lying strictly between consecutive squares (`minima_product_square_gap`, certifying the 40895199 support bound), and direct half-fibre functional counts. Registered as graph node `ranked-smith-cut-input`. The finite vector-space half-fibre product identity in general, actual local-character and tensor bridges remain unformalized.
