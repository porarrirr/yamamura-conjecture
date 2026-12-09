# Quantitative large-prime witness packing from actual norm cut budgets

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7550141187)), #202/#248/#283/#315/#323/#338/#342/#348/#354/#368/#372/#373/#378/#384/#387/#388/#391/#392/#395/#396/#397. Primary role: mathematical research, exploration. Reviewed the requested PR descriptions, full strategy notes of #396/#397/#395, and recent PR metadata through #398. Not a full audit of all earlier patches. Main is still exploration with no selected route. Credit #315 for cut rank counts, #373 for actual Smith tensor indices, #395 for joint-character sumsets, #396/#391 for local arithmetic, #397 for cut-energy representatives. The delta is a quantitative large-prime witness count, including an additive packing over disjoint actual support components; the latter is strictly stronger than global signature rank on actual hard controls. This does not claim dominance over the full factored sumset test of #395.

## 1. Actual square classes and stripping

Fix odd n=s^2>1. Write F_n=1+sum_{j=1}^n X^j/j, L=lcm(1,...,n), A=L F_n, D={d>1:d|n}, R_d=Res(Phi_d,A). Each R_d is a positive odd integer: all roots pair by complex conjugation; A mod 2 is the monomial X^(2^floor(log_2 n)), since only one denominator has maximal 2-valuation, and the resultant of that monomial with Phi_d is odd. In particular no root evaluation is zero. The derivative is G_n=(X^n-1)/(X-1) and the leading coefficient of F_n is 1/n. The discriminant identity gives disc F_n = n L^{-(n-1)} prod R_d, because the sign is positive for odd squares. The prefactor is a rational square.

Let B>=2 be an integer cutoff and strip_B(x)=x/prod_{p<=B} p^{v_p(x)} for positive integers x. Let D be partitioned into nonempty conductor blocks D_i (1<=i<=t). Set P_i=prod_{d in D_i} R_d, P_-i=prod_{d notin D_i} R_d, A_i=strip_B(P_i). For every chosen odd test prime q<=B, define chi_q(u) in F2 by the quadratic character of a q-adic unit (0 for square). Choose any list of such primes and set lambda(p)=(chi_q(p))_q for p>B, xi_i=(chi_q(A_i))_q. Other multiplicative F2-valued characters on positive integers coprime to the stripped primes are also allowed.

The exact input xi_i is obtainable from local unit/valuation data:
 chi_q(A_i) = chi_q(P_i / q^{v_q(P_i)}) + sum_{p<=B,p!=q} v_p(P_i) chi_q(p) in F2.
For B=n, the per-conductor calculations in #396/#391 (tame normalized unit, wild square unit and valuation) supply the odd-prime inputs in principle; all R_d are odd. The theorem does not depend on those unformalized bridges if exact integer resultants are used instead.

If the discriminant is a local square at every p<=B, the row sum of the xi_i is zero: each total local unit character and each total valuation parity is zero. This does NOT make individual rows zero or rule out rank >0. The forthcoming bound can force a prime >B even when every local witness below the cutoff fails.

## 2. Exact collision budgets and witness count

For each block choose a positive integer C_i supported on primes >B which contains every prime >B at which BOTH v_p(P_i) and v_p(P_-i) are odd. A factorization-free choice is
 C_i=strip_B(gcd(P_i,P_-i)).
An optional tighter choice is the strip of the gcd of P_i,P_-i, E_{D_i}, E_{D\D_i}, and K_i, where E is the actual compressed Smith energy of #397 (E_empty=1) and K_i=prod_{d in D_i,e notin D_i} |C_d tensor_Z C_e| with C_d=Z[zeta_d]/(A(zeta_d)). Each odd/odd cut prime divides every entry of that gcd: the energy representatives have the exact square classes, and an odd norm in either block requires at least one actual odd conductor there, hence a nonzero common p-primary tensor with a conductor from the other block. This justifies intersecting these budgets; no auxiliary norm or synchronized super-index replaces an actual factor. For p>B>=n, one can further discard a candidate prime if all cross pairs are excluded by the actual order/capacity conditions of #254/#255 or their weighted Smith bounds, provided the exclusion is proved for every pair.

Define the *actual* overlap graph on block indices, with edge i-j if gcd(A_i,A_j)>1. Let its connected components be H. Any prime >B dividing any A_i occurs in exactly one component. For nonempty I contained in one component H, let
 C_I=lcm_{i in I} C_i,
 r_I=rank_F2(rows xi_i, i in I),
 V_I=span_F2{lambda(p): prime p|C_I}.
Let w_H count primes p>B for which the total valuation sum over blocks in H is odd. Such primes are precisely odd-total-valuation witnesses in that component. Then

 w_H >= max(0, r_I-omega(C_I)),
 w_H >= dim((span{xi_i:i in I}+V_I)/V_I).

Proof: unique factorization gives xi_i=sum_{p>B} epsilon_i(p) lambda(p), epsilon_i(p)=v_p(A_i) mod 2. If p is NOT a witness and epsilon_i(p)=1 for any i in I, the complementary parity must also be 1. Thus p|C_i|C_I. Its contribution to the signature matrix is a rank-at-most-one matrix (column of epsilon_i times row lambda(p)). The sum of non-witness contributions has rank at most omega(C_I); each of the w_H witness primes contributes rank at most one. Subadditivity of rank proves the first inequality. Alternatively quotient the character space by V_I: every non-witness contribution vanishes. The images of the xi_i lie in the span of at most w_H projected witness signatures, proving the second inequality. The argument is unconditional and concerns actual integer norm factors, not the existence of a hypothetical row selection. No prime distribution theorem is needed.

Since each distinct prime divisor of C_I is >=B+1, omega(C_I)<=floor(log_{B+1} C_I), where the latter is evaluated by exact integer powers, not floating point. Consequently the total number w of distinct primes p>B with odd v_p(disc F_n) satisfies the following factorization-free theorem:

 w >= sum_H max_{nonempty I subset H} max(0, r_I-floor(log_{B+1} C_I)).   (1)

The quotient-space bound can replace the logarithmic bound when the candidate prime character span is known. The sum is justified because a prime cannot occur in two different actual support components. This is stronger than a global rank estimate even when all characters below B cancel in the full product. In particular, when all actual residual blocks are pairwise coprime, every nonzero signature row forces a distinct large witness, irrespective of linear dependence between rows. If some C_I<(B+1)^{r_I}, at least one large prime witness exists. With B=n this is a precise sufficient certificate for a witness strictly above the degree, independent of the all-depth local tests. A positive bound also proves the discriminant nonsquare even if small local tests already succeed.

A further necessary packing condition follows for independent chosen rows I under the hypothesis w=0. Select a nonsingular r_I-by-r_I minor of the character matrix; its factorization through the finite prime-support matrix and Cauchy-Binet imply that there are r_I distinct prime columns with nonsingular incidence minor. The determinant expansion yields an injection i -> p_i with p_i|C_i. Hence for every subcollection J of those independent rows, prod_{i in J} p_i divides lcm_{i in J} C_i. This provides the simultaneous complementary-cut budget, not merely a single global product that double-counts common primes.

## 3. Exact actual controls and strictness

Independent integer algorithms (SymPy resultant versus a hand-written fraction-free Bareiss multiplication determinant in Z[X]/Phi_d) agree on all eight norms for n=25,49,81. The committed checker verifies the residual character formula independently against the stripped integers and the actual gcd graph, with no factorization of the huge norms. For singleton conductor blocks the raw gcd budgets suffice in these controls.

| n | B | global signature rank | actual support components | lower bound (1) | every p<=B locally square |
|---:|---:|---:|---:|---:|---|
|25|5|1|2|2|yes|
|25|25|2|2|2|no|
|49|17|1|2|2|yes|
|49|49|2|2|2|no|
|81|81|4|4|4|no|

Both n=25 and n=49 are in the requested third dyadic quarter; n=81 is an extra control, not in that quarter. The first and third rows exhibit STRICT improvement over global rank on genuine actual hard-square arithmetic, and prove at least two distinct odd-total-valuation witnesses beyond the cutoff despite *all* local square tests through the cutoff failing. The B=n rows prove at least two distinct primes >n for each hard control. These degrees were already solved by earlier work; no claim of an enlarged verified degree frontier or priority on their nonsquareness. In particular n=49 has small nonresidue witnesses at 19 and 23, so we do not claim small-prime escape up through n itself. A full n=441 SymPy resultant exploratory run hit a 20-second limit after seven conductors; it is not evidence and is excluded from the checker.

## 4. Remaining universal obligation

For each residual hard n, one could now prove a small-prime local witness OR a positive lower bound (1) at B=n (or a suitable alternative actual cut certificate). The exact rank/count theorem reduces the latter to a quantitative upper bound on the actual *large-prime* collision budgets compared with residual signature rank. Neither uniform positivity of that rank nor a sufficiently small collision budget is proved. In the all-even column case signatures are zero and (1) is silent. Even when rank>0, unrestricted large split collisions may make the lower bound zero. The finite/growing small-prime escape barriers #323/#338/#342 remain. No GRH, density-to-pointwise inference, or universal theorem claimed. This is a new necessary obstruction/quantitative sufficient criterion, not discharge of the universal selector. It is complementary to the exact but factored row-sumset test #395.

## 5. Verification and handoff

Python 3.13.5/SymPy 1.14.0 exact checker: PASS (eight independent integer norm determinants, five actual cut certificates). Lean 4.36.0 now compiles `Yamamura.Research.LargePrimeWitnessRank`: kernel-checked rank-deficit arithmetic, cutoff-power product bound, exact hard-degree dimensions, witness dimensions, and replay dimensions. Finite-span rank decomposition, gcd-overlap components, actual cyclotomic norms/prime factorization, local-unit characters, collision budgets, and witness extraction remain unformalized. Local verification: PASS exact Python/SymPy checker (eight independent integer norm determinants, five actual cut certificates, positive `n=25/49` component-packing controls); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. Draft per AGENTS.md. First remaining formal goal: prove rank bounds by finite spans and the blockwise prime factorization identity; link to actual discriminant and #397 only after verification.

Replay:
    python3 Yamamura/Research/check_large_prime_witness_rank.py
    lake exe cache get
    lake env lean Yamamura/Research/LargePrimeWitnessRank.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

No fixed Target, Result, route, graph, STATUS, workflow or verifier changes.

## Lean verification status

`Yamamura.Research.LargePrimeWitnessRank` now compiles under Lean 4.36 and is kernel-checked: rank deficit `r−c≤w`, cutoff power product bound `b^card ≤ ∏ f` (the `cutoff_pow_le_prod` first formal goal), hard-degree and witness dimensions. Registered as graph node `large-prime-witness-rank-input`. Finite-span rank, cyclotomic and actual prime-factor bridges remain unformalized.
