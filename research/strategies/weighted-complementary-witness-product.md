# Weighted complementary-cut lower bound for the actual odd-valuation witness product

Refs #1 (target/exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7550379744), #202/#248/#283/#354/#368/#372/#378/#384/#387/#388/#391/#392/#396/#397/#402/#407/#409/#411/#412/#415/#419/#421. Primary role: mathematical research. Latest metadata reviewed through #421. Credit #235 for complementary private support, #373/#397 for the actual tensor/Smith cuts, #396 for exact local squareclasses, #411 for simultaneous character-section product budgets and #412/#415 for witness counts. The delta is an unconditional quantitative lower bound on the product of actual odd-total primes, even without a total-squareness assumption, with label-specific intersection and weighted lcm budgets. It is not a claim of priority on the cut or character methods, or dominance over #395's fully factored feasible-row sumset.

## 1. Definitions and exact theorem

Fix an odd square n=s²>1, A=L F_n, L=lcm(1,...,n), D={d>1:d|n}, R_d=Res(Phi_d,A)>0, as in #397. Let V=F_2^D and t=1 in V. For x in V write R(x)=prod_{d:x_d=1}R_d. For an integer cutoff X>=2 define K(x)=prod_{p>X, v_p(R(x)) odd}p (empty product 1). The polynomial is fixed at the original n throughout. Since F_n'=G_n and n is an odd square, disc(F_n)=n L^(1-n) R(t), so K(t) is exactly the product of the above-cutoff odd discriminant-valuation witness primes. At X=n every such prime is above the degree. If every prime <=X is locally square, then K(t) is also the entire positive squarefree kernel of the rational discriminant.

Choose any subspace U of V such that t is not in U, and let r=dim U>0. For each nonzero x in U choose any positive integer C_x such that every prime p>X with v_p(R(x)) and v_p(R(x+t)) both odd divides C_x. Sound choices are the >X part of gcd(R(x),R(x+t)), or of the gcd of the two actual #397 energies / #402 alternating Smith representatives. One may intersect these choices with the >X part of the product of actual cross-cut tensor indices, since an odd block valuation implies some odd conductor valuation on each side. These choices preserve actual arithmetic; no abstract norms replace the R_d.

For each nonzero linear functional ell in U*, define
    Q_ell = gcd_{x in U, ell(x)=1} C_x.
For arbitrary nonnegative integer weights w_x (x in U minus 0) with W=sum_x w_x>0, define
    B_ell = sum_{x:ell(x)=1} w_x,
    B = lcm_{ell!=0} Q_ell^(B_ell).

**Theorem.** For any rigorous positive integer lower bounds M_y<=K(y), y in U minus 0 or their complements y+t,
    K(t)^W * B^2 >= prod_{x!=0} (M_x M_(x+t))^(w_x).
In particular a strict violation with K(t)=1 forces an actual odd-valuation prime >X. More quantitatively, K(t) is at least the W-th root of the right product divided by B². The test remains valid if local signatures have rank zero and any independent arithmetic lower bounds are available. No distribution theorem is required.

**Proof.** For each p>X write b_p=(v_p(R_d) mod2)_d. If b_p·t=1, exactly one of b_p·x and b_p·(x+t) is 1. If b_p·t=0, the two bits coincide, and both are 1 exactly when ell_p(x)=1, where ell_p=b_p restricted to U. Put P_ell=prod p over p>X having b_p·t=0 and ell_p=ell, for ell!=0. Thus
    K(x)K(x+t) = K(t) * prod_{ell(x)=1} P_ell².
The integers P_ell are pairwise coprime. For each ell(x)=1 every prime of P_ell is odd in both actual blocks, hence P_ell|C_x, and P_ell|Q_ell. Multiply the displayed equalities to powers w_x:
    prod_{x!=0}(K(x)K(x+t))^w_x
      = K(t)^W * (prod_{ell!=0} P_ell^B_ell)^2.
Since the P_ell are pairwise coprime, their powered product divides the lcm B, not just the product of the corresponding powers of Q_ell. Replace each K(y) by its lower bound to finish. QED.

The exact identity also proves that any upper bound for K(t) imposes a simultaneous constraint on *all* nonzero cuts. It distinguishes private odd-total primes, which occur once in every complementary pair, from cancelling even-total primes, whose labels determine the cuts they can occupy.

## 2. Relation to the aggregate budgets and local formulas

For equal weights w_x=1, each B_ell=2^(r-1), recovering the half-fibre count behind #411 while retaining the odd-total witness product. For arbitrary weights the crude global bound using a common collision integer C=lcm_x C_x would be C^max B_ell. Our B divides that integer; the inequality can be strict even for the actual harmonic norms (see below). The method also recovers the single-cut bound K(t)>=M_x M_(x+t)/C_x². It is a weighted simultaneous upper budget for the collision contribution, rather than just a rank bound on the number of witness primes. It does not assert that all weighted inequalities imply the full #395 feasible-row condition.

To obtain M_y without factoring R(y), strip the small primes <=X from R(y), using their exact valuations, and evaluate its quadratic characters at odd t0<=X. Specifically the character of K(y) at t0 equals the character of the t0-free unit of R(y) times the product over p<=X, p!=t0 of (p/t0)^v_p(R(y)). The stripped prime factors are units at t0, and inversion does not change a quadratic character. At 2 the odd residue mod8 can likewise be computed after stripping. Thus #396/#391's exact conductor valuations and unit residues (with the wild corrections) supply the input, even when the local discriminant itself is square. A rigorous lower bound is the least positive integer coprime to every p<=X matching these characters (relaxing squarefreeness is safe). Additional unconditional restrictions on the actual block kernel, e.g. the #413/#414/#421 lifting subgroup conditions, can strengthen each M_y. No assumption about a moving modulus is made.

If all local tests through n vanish, K(t) is the full squarefree kernel; applying this theorem with X=n can force an above-degree prime without selecting its congruence class or computing a complete factorization. If every K(y)=1 the inequality is vacuous, so this does not exclude the all-even case. The lower bounds and collision budgets still need a uniform comparison for every residual n. #407's small-prime escape and #419's full-seed conductor obstruction are not bypassed merely by this reformulation. No universal witness or new solved degree claimed.

## 3. Independent exact checks

Python 3.13.5, SymPy 1.14.0: exact full-coefficient versus grouped cyclotomic integer resultants at n=49 and n=99; 1000 independent random finite valuation profiles for the exact complementary identity, disjoint label divisibility and weighted inequality.

* Hard n=49, X=17: every small local class is square (R_7,R_49 are odd and 1 mod8, and the full product has positive signs at all odd primes <=17). Actual complementary gcd is 1 and the least rough integers matching the two odd-prime signatures are both 919. Hence the product of actual odd-total primes >17 is >=844561. At X=49 the corresponding minima are 67999 and 170101, giving the product >=11566697899 for primes >49. These are product lower bounds, not claims of computing K(t) exactly; n=49 was already solved by earlier work.
* Actual n=99 (not a square-degree control), X=17: after stripping the actual norms, the only nontrivial pair gcd is gcd(R_3,R_9)=19, with both valuations exactly one. U spanned by the cuts {11} and {3}; for x=1,2,3 the actual C_x are 1,19,19. Thus Q_1,Q_2,Q_3=1,19,1 with binary labels in that basis. Weights (2,1,0) give B=19 whereas the crude common budget is 19³=6859. This is strict arithmetic improvement on actual norms, not an abstract replacement, nor a new hard-degree exclusion.

Replay the companion checker. Lean 4.36.0 now contains `Yamamura.Research.WeightedComplementaryWitness`: a kernel-checked Boolean form of the primewise complementary-pair identity, the weighted witness endgame, and exact arithmetic for the hard `n=49` lower bounds and strict actual `n=99` budget. Pairwise-coprime lcm divisibility, the weighted product inequality in full generality, exact resultant/norm bridges, and character-lower-bound extraction remain unformalized. The checker was made compatible with Python 3.9 by replacing `int.bit_count` with an equivalent count. Local verification: PASS checker (1000 profiles and both actual controls); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). Draft per AGENTS.md. First remaining formal goal: pairwise coprime lcm divisibility and the actual norm bridge. First unresolved mathematical goal: find weights, block lower bounds and actual collision upper bounds with strict violation for every residual hard n, or an independent theorem excluding the all-even case. This PR does not discharge that universal obligation.

    python3 Yamamura/Research/check_weighted_complementary_witness.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

No Target/Result/graph/STATUS/route/workflow/verifier changes.

## Lean verification status

`Yamamura.Research.WeightedComplementaryWitness` now compiles under Lean 4.36 and is kernel-checked: primewise complementary-pair bit identity, the weighted witness endgame (strict violation impossible when K = 1), hard n = 49 lower-bound arithmetic `919² = 844561` and `67999·170101 = 11566697899`, and the n = 99 weighted budget comparison `19 < 19³`. Registered as graph node `weighted-complementary-witness-input`. The finite primewise identity, lcm divisibility, and actual norm bridges remain unformalized.
