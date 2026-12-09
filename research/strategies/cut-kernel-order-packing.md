# Multiplicative-order packing for actual complementary squarefree kernels

Refs #1 (scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7550555280), #202/#248/#283/#354/#368/#372/#378/#384/#387/#388/#391/#392/#396/#397/#402/#413/#414/#417/#421. Primary role: mathematical research; target, exploration. Base 00c744462ecc6345bdaab4d24841d3acf07b9029. Credit #253/#254 for the actual coset budget, #396 for exact local wild/tame calculations, #397/#402 for global Smith compression, #413/#414/#417/#421 for conductor lifting cuts. New delta: a sharp aggregate order-component packing lower bound on the number and mass of large primes needed for actual complementary cancellation. It is not stronger than the full factored per-prime support data of #253/#395.

## 1. Actual norms and the large-prime support budget

Let n=s²>1 be odd, L=lcm(1,...,n), A=L F_n, D={d>1:d|n}, R_d=Res(Phi_d,A)>0. The norms are actual, not auxiliary cyclotomic values. Complex conjugate pairs and nonvanishing (e.g. mod-2 monomial reduction) give positivity. The derivative F_n'=G_n=(X^n-1)/(X-1) yields disc(F_n)=n Res(G_n,F_n) because n=1 mod4; consequently its rational squareclass is [prod R_d]. Let U be a nonempty proper upper block of D, all its conductors divisible by c>1. Let V=D minus U. Define H=lcm of oddparts(q-1) for all primes q dividing any d in U. This can be smaller than using every prime of n.

For p>n and d in U, if v_p(R_d) is odd then f_d=ord_d(p) is odd: every prime ideal above p in Q(zeta_d) has this residue degree, and v_p(R_d) is the sum of the ideal valuations multiplied by f_d. Moreover put B=ord_rad(d)(p), J=d/gcd(d,p^B-1); odd-prime LTE gives f_d=B J and B|H. The actual harmonic full-coset inequality of #253/#254 is (J+1) f_d <= n.

For clarity, the harmonic input can be proved directly. A primitive d-th root z with F_n(z)=0 in characteristic p exists by resultant vanishing, since p>n makes L a unit. Its relative Frobenius orbit over F_(p^B) fills the J-element fibre X^J=y, y=z^J. Indeed y has order gcd(d,p^B-1)>1 and lies in F_(p^B); the orbit has J distinct roots. Put M=n/J and group F_n(X)=sum_(r=1)^J X^r B_r(X^J), where B_r(Y)=sum_(i=0)^(M-1)Y^i/(Ji+r) for r<J, and B_J(Y)=Y^(-1)+sum_(i=0)^(M-1)Y^i/(Ji+J). Every B_r(y)=0, by the fibre polynomial degree J-1. Let D0=JY d/dY and S=1+Y+...+Y^(M-1). Then (D0+r)B_r=S, including r=J, and S(y)=0. With w_r=(-1)^(r-1) binom(J-1,r-1), finite differences give sum_r w_r(-r)^i=0 for i<J-1. Iterating the differential identity gives D0^k(sum w_r B_r)(y)=0 for k=0,...,J: the last surviving possible term is a multiple of S(y)=0. Thus the nonzero polynomial Y sum w_r B_r (constant coefficient w_J, degree <=M) has multiplicity at least J+1 at y and all its B conjugates, since p>n. Hence (J+1)B<=M, proving the inequality. The derivation works on the actual F_n and does not assume a split prime.

Write g=ord_c(p). Since g|f_d and B|H, g/gcd(g,H) divides J by comparing every prime exponent. It follows that
    g odd,     C(g):=(1+g/gcd(g,H))*g <= n.                 (1)
In particular ord_c(p^H)=g/gcd(g,H) <= s-1, but (1) retains the *joint* tame-order cost even when this last defect bound holds. This uses the known #253 capacity, not a new local valuation formula.

## 2. Sharp aggregate order packing

For any odd positive integer f define its coprime prime-power components f_i=ell_i^v_ell_i(f). A bin is a nonempty subset of components, of order u=product of its components. It is feasible iff C(u)<=n. Define beta(f) as the minimum number of feasible bins partitioning all components; beta(1)=0 and beta=+infinity if no partition exists. For even f define beta=+infinity.

Theorem A (exact finite-group relaxation). In (Z/cZ)^*, the minimum number of elements of odd order g with C(g)<=n whose product is a given unit a equals beta(ord_c(a)). Repetition of elements is allowed. Infinity means no representation. This equality is about the residue-group relaxation only, not about products of actual primes.

Proof. In an abelian group, ord(product a_j) divides lcm_j ord(a_j). For each prime-power component f_i of f=ord(a), choose a j with f_i|ord(a_j). Assign all components to such j, discard empty bins. Their pairwise coprimality gives u_j|ord(a_j). The cost C is monotone under divisibility, since u|v implies u/gcd(u,H)|v/gcd(v,H), so each bin is feasible. A product of odd-order elements cannot have even order. This proves the lower bound. Conversely for any feasible partition f=prod u_j, use CRT to choose e_j=1 mod u_j and 0 mod f/u_j (for a single bin take e_j=1). Then sum e_j=1 mod f, and ord(a^e_j)=u_j. The elements a^e_j have the permitted orders and their product is a. For f=1 the empty product is 1. QED.

Theorem B (actual global cut). Let X>=n be an integer, and let P be any set of primes >X. For a conductor block B let K_P(B) be the product of primes in P with odd valuation in prod_(d in B) R_d. Equivalently it is the restriction to P of sf(E_B) from #397 or sf(J_B) from #402. Put K=K_P(V), f=ord_c(K) (K is coprime to c).

If the total actual valuation is even at every p in P, then
    beta(f) <= omega(K),     K >= (X+1)^beta(f),           (2)
where an infinite beta is impossible. Thus beta(f)=infinity, or K<(X+1)^beta(f), forces a prime p in P with odd discriminant valuation, hence a genuine Q_p witness above n. The statement does not presume that small-prime units or the full discriminant are already known to be nonsquare.

Proof. Even total parity on P gives K_P(U)=K_P(V) as exact positive squarefree integers. Every prime p dividing K_P(U) divides at least one actual R_d, d in U, to an odd power. Thus each p has allowed residue by (1). Apply Theorem A to the product of these distinct primes and multiply their lower bounds p>=X+1. Contraposition proves the witness claim. QED.

One can also use a sharper mass bound. For every feasible bin u define a_X(u) as the least odd integer a>X coprime to c with g=ord_c(a) odd, u|g and C(g)<=n; set it to infinity if no such a exists. It can be computed by enumeration through X+2c, since c is odd. For each actual admissible partition provided by Theorem A's lower-bound proof, K>=prod a_X(u). Hence K is at least the minimum of these products over feasible partitions. No prime distribution theorem is required. Distinct primes can only increase this lower bound. If a bound for the actual common cut budget gcd(J_U,J_V) or prod_(d in U,e in V) gcd(R_d,R_e) is smaller than this required mass, the square hypothesis also fails, since K divides both budgets under even total parity.

Unlike a coordinatewise Teichmueller congruence, (2) can require several different common primes although every individual prime-power order component satisfies its capacity. The theorem uses actual canonical squarefree kernels; it is NOT valid to apply odd-order tests to arbitrary representatives E_B or J_B before removing their square factors. #396/#391 supply exact small-prime parity for this stripping where their mathematical hypotheses are established; our >n proof itself is independent of the all-depth formula. No claim of efficient computation of the full canonical kernel is made.

## 3. Strict arithmetic relaxation control and independent actual controls

Hard n=53361=231² (3*2^15<=2n and 4n<7*2^15), U={n}, c=n, H=lcm(1,3,5)=15. The prime p=53377 has ord_c(p)=1155=3*5*7*11; its orders modulo 9,49,121 are 3,21,55. It satisfies all three single-coordinate cost tests and the mixed defect bound of #421 (1155/gcd(1155,15)=77<231), and the #413 coordinate-level lifting congruences at level one. Yet C(1155)=90090>53361, while the partition 21,55 is feasible; beta=2 exactly. Thus a complementary residual kernel K=53377 would be rejected by (2), even though the coordinate congruences and coarse defect bound alone permit it. This is a strict restriction on possible actual cut kernels, NOT an assertion that p divides a norm at this degree or that K actually equals this value. #253's full per-prime capacity also rejects p at the upper conductor. No priority or dominance claim over the full factored support test.

Actual independent control n=49,p=88725463: L F_49 exact integer resultants have 427 and 2998 bits for d=7,49; residues modulo p² are 4966118901317472 and 6837076658890838, respectively. Thus restricted lower kernel for P={p}, U={49}, equals p and the upper kernel is 1. Here ord_49(p)=7, H=3, cost=56>49, beta=infinity, so the theorem certifies an actual above-degree witness; this is the known control from #406/#305-type criteria, not new degree coverage. An independent direct full root census n=441,p=883 yields exactly one singular root 780 of order 441 with F_441 value 736422 mod 883², valuation one (credit #234/#397).

Independent modular-unit-group BFS (not order-bin DP) verifies the exact relaxation on 37,596 units across (n,c)=(225,225),(441,441),(2025,2025),(13689,13689),(53361,53361). Reproducible checker uses Python 3.13 / SymPy 1.14.0. A separate exploratory search for a strict newly solved actual cut instance found none in the tested small-conductor sample; it is not used as proof evidence.

## 4. Remaining gap and formal verification

The new lower bound reduces the admissible aggregate cancellation configurations, but does not force a violated bound at every residual hard n. In particular K=1, large enough K supported on allowed orders, and unrestricted fully split primes remain possible. No actual degree beyond the finite frontier is claimed, no density/GRH argument is used, and no universal witness existence or conjecture proof has been obtained. Exact #396 local-square tests through n plus (2) still need a uniform theorem that at least one actual cut violates the mass/order bound or another actual local witness exists. The first mathematical goal is a uniform actual-kernel mass upper bound or nontrivial forbidden order/mass relation, including the all-even case. The latest local-escape results #407/#419 do not supply that goal.

Lean 4.36.0 now compiles `Yamamura.Research.CutKernelOrderPacking`: kernel-checked monotone budget/product-mass lemmas plus exact strict order-packing dimensions and replay dimensions. Finite-abelian-group order divisibility, CRT decomposition, order-bin packing, actual coset/norm bridge, and witness application remain unformalized. Local verification: PASS exact Python/SymPy checker (37,596 modular units by independent BFS, strict control, actual `n=49` forbidden-order control, full `n=441` root census); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. Draft under AGENTS.md. First remaining formal goal: formalize order-divisibility in a finite abelian group, CRT decomposition, and #253 actual coset bridge. Replay:
    python3 Yamamura/Research/check_cut_kernel_order_packing.py
    lake exe cache get
    lake env lean Yamamura/Research/CutKernelOrderPacking.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

No Target/Result/graph/STATUS/route/workflow/verifier edits.

## Lean verification status

`Yamamura.Research.CutKernelOrderPacking` now compiles under Lean 4.36 and is kernel-checked: budget monotonicity transfer and the elementary mass bound `(B+1)^len ≤ ∏ xs` for large-prime products — the order-packing arithmetic inputs. Registered as graph node `cut-kernel-order-packing-input`. Finite group order divisibility, CRT packing, and actual harmonic norm bridges remain unformalized.
