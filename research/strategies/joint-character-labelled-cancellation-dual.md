# Joint character-labelled cancellation dual for actual cyclotomic norms

Refs #1 (scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7549165815), #315/#323/#338/#340/#341/#342/#348/#357/#358/#360/#365/#367/#369/#370. Mathematical research; latest PR metadata through #372. Credit #357 for the single-character component obstruction and #365 for per-prime perfect matching. This is a simultaneous-character refinement, not a universal nonsquareness result.

## 1. Actual factors and eligible edges

Fix any odd n>1, A=L F_n, L=lcm(1,...,n), D={d>1:d|n}, R_d=N_{Q(zeta_d)/Q}(A(zeta_d)) as in #341. These are positive nonzero integers: conjugate pairing gives positivity, and the reduction A(X)=X^(2^floor(log2 n)) mod 2 gives nonvanishing at odd-order roots (the unique multiple of the highest 2-power in [1,n]). Let M_{p,d}=v_p(R_d) mod 2. No assumption on the factorization of n is required.

For p|n, put d'=d/p^v_p(d), with ord_1(p)=1; for p not dividing n use d'=d. At every prime of Q(zeta_d) over p the residue degree is f_d(p)=ord_{d'}(p), by the usual cyclotomic decomposition theorem, including wild ramification. Thus v_p(R_d)=f_d(p) times a sum of nonnegative integer ideal valuations. Odd entries require odd f_d(p), even at ramified p. This avoids treating ramified pairs as wholly unrestricted.

Take a finite labelled set of candidate edges (p,d,e), d!=e. Require it to contain every pair with M_{p,d}=M_{p,e}=1. For example for p not dividing n require both residue degrees odd and require p^(f_d f_e) to divide the oriented synchronous index of #365. Intersect with #357 and #360/#369, and any proved necessary filters from #340; retain only thresholds whose hypotheses hold. These are finite for distinct conductors by the nonvanishing difference/index results. At p|n include every pair with odd f_d,f_e, unless a stronger proved ramified filter is available. One can unconditionally use gcd(R_d,R_e) instead of any candidate index; its support is finite. The following theorem needs only the edge-containment property. The cyclotomic-index bridges in the other draft PRs are not claimed Lean-checked here.

## 2. Joint theorem

Choose any k odd test primes l_i. Define c(p) in F2^k by c_i(p)=0 for p=l_i, otherwise c_i(p)=0 or 1 according as (p/l_i)=+1 or -1. Define y_d by the normalized Legendre signs of R_d/l_i^v_l_i(R_d), coordinate by coordinate. This definition handles singular test primes and satisfies y_d=sum_p M_{p,d} c(p) exactly by multiplicativity, including p=2.

In the space W=(F2^k)^D, let g_{p,d,e} have c(p) at d and e, and zero elsewhere. Let H be the span of these labelled edge vectors. Then
    P_n square ==> y=(y_d) in H.
Indeed each row of M has even weight under the square hypothesis. Pair its active vertices arbitrarily into a matching. Every matched edge is eligible, and summing those vectors over all primes reproduces y, componentwise. Empty rows contribute zero. No selection of matching independent of p, coprime-square inheritance, or complement neutrality is assumed.

Dual formulation: assign to each conductor d a possibly different lambda_d in F2^k. If for every eligible edge
    <lambda_d+lambda_e,c(p)>=0,
but
    sum_d <lambda_d,y_d>=1,
then P_n is nonsquare. Proof: pair the vertices in each even row, so each matched contribution to the latter sum is zero. Conversely, by nondegeneracy of the standard dot product on finite-dimensional F2 spaces, such a dual assignment exists iff y is not in H. This converse concerns the linear relaxation, not the actual square hypothesis.

The theorem applies to every complementary cut simultaneously: taking lambda constant on a block and zero elsewhere recovers the cut-character condition. Independent scalar projections (even every linear combination of the k test characters) recover only particular duals; a vertex-dependent lambda is genuinely more general. The new test can be implemented by sparse binary Gaussian elimination with |D|*k coordinates; no enumeration of all cuts is required. One can use candidate edge character spans instead of listing repeated generators. A safe overapproximation only weakens the test.

## 3. Strictness

Take three vertices a,b,c, labels u=(1,0), v=(0,1). Edge ab has label u, bc has v, ac has u+v. Consider y_a=y_b=v, y_c=0. Every nonzero scalar projection of the label space has a connected two-edge graph. The projected vector has total zero, so passes every single-character component test (including all linear combinations).
But lambda_a=u+v, lambda_b=u, lambda_c=0 annihilates all three edge generators. Its pairing with y is 1. Hence y is outside the joint span. These are abstract data, not a claim that these particular edge supports and signs occur for actual harmonic norms. Labels can be realized as prime character vectors at tests 3 and 5, with p=11,7,17 respectively.

## 4. All-even branch, scope and remaining obligations

If every row is zero, all y_d=0 at every test prime, so the joint certificate cannot falsely prove a witness. Conversely any nonzero y_d implies some odd prime valuation in that factor, since all factors are positive. More strongly, if sum_d y_d!=0, a witness exists without any edge computations, including when the local discriminant valuation at the test prime is even. The theorem includes, but does not universally exclude, the all-even case.

The unresolved arithmetic obligation is to prove that for every remaining hard composite square either some actual row is odd, or enough actual characters and sound eligible edges force y outside H. The latter requires an independent arithmetic argument, not merely the definition of H. #348 controls selected blocks under a totient/conductor budget, not the full vector and not edge labels uniformly. #323/#338 neutral inflation and #342 growing-precision escape prevent a fixed-prime-pool argument or unrestricted induction; exact support information alone need not force nonzero row sum. No new coverage beyond the known frontier is claimed. The converse of the joint criterion is not a proof of squareness because a linear combination need not be a matching with the actual rows. A stronger finite relaxation would restrict each prime to a matching respecting the band budget in #315, but it also requires a uniform arithmetic separation theorem.

## 5. Verification and handoff

Standalone Python 3.13.5 / SymPy 1.14.0: exhaustive 64 labelled simple graphs on three vertices, 4096 vector membership comparisons against the annihilator, strict example checked against all scalar projections. Exact actual modular norm resultants for n=9,81,441 at ten odd primes per degree; the hard composite control n=441, d=(3,7,9,21,49,63,147,441), p=13 gives signs (0,0,1,1,0,0,1,0), so the whole product is nonsquare at this already known degree. This is a control for actual norm signs, not an actual strict joint-only example.

Lean 4.36.0 now compiles `Yamamura.Research.JointCharacterCancellation`: kernel-checked characteristic-two edge annihilation, no-edge representation obstruction, exact hard-degree dimensions, and replay dimensions. Row pairing, character multiplication, labelled-edge incidence spans, synchronized collision graphs, linear-algebra converse, modular resultant characters, ramified row labels, and the actual cyclotomic bridge remain unformalized. Local verification: PASS Python/SymPy checker after Python 3.9 compatibility fix (64 labelled graphs, 4096 vector decisions, strict abstract witness 7, exact modular resultants at n=9,81,441 and 10 test primes each); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. First formal goal: compile the elementary lemma, then formalize row pairing and character multiplication; first mathematical goal: uniform joint separation (including all-even case), or a genuinely new actual witness. Draft per AGENTS.md; no Target/Result/proof graph/route/status/verifier changes.

    python3 Yamamura/Research/check_joint_character_cancellation.py
    lake exe cache get
    lake env lean Yamamura/Research/JointCharacterCancellation.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## Lean verification status

`Yamamura.Research.JointCharacterCancellation` now compiles under Lean 4.36 and is kernel-checked: equal endpoint edge values force the characteristic-two weighted edge sum to vanish (`edge_annihilator`), and a nonzero paired sum therefore contradicts any edge representation (`no_edge_representation`). Registered as graph node `joint-character-cancellation-input`. The pairing/character bridge and converse separation remain unformalized.
