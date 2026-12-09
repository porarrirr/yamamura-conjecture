# Above-degree witnesses from reciprocal Jacobi probes on actual gcd-free norm factors

Refs #1 (scope comment 7550366156), #202/#248/#283/#354/#368/#372/#378/#384/#387/#388/#391/#392/#396/#397/#395/#415/#416. Primary role: mathematical research, exploratory target. Latest PR list checked through #421. Main remains at 00c744462ecc6345bdaab4d24841d3acf07b9029. Credit #415 for residual rank and actual overlap components, #397/#416 for exact squareclass compression. This is an independent sufficient large-prime witness/count criterion, not a universal selector.

## Exact theorem

Fix an odd square n=s^2>1 and integer B>=n (the statements also work for B>=2). Let L=lcm(1,...,n), A=L F_n, D={d>1:d|n}, R_d=Res(Phi_d,A). The actual R_d are positive by conjugate pairing and odd because A mod 2 is a monomial and Phi_d has constant term 1. The derivative G_n and leading coefficient 1/n give disc(F_n)=n L^{-(n-1)} prod R_d, hence the same rational squareclass as the product. For each block of a partition of D let P_i be its product, and A_i=strip_B(P_i) remove all powers of primes <=B. No auxiliary norm is used.

Construct a gcd-free basis of the actual A_i: pairwise coprime integers b_j>1 with nonnegative exponent vectors e_j such that A_i=prod_j b_j^{e_ij}. Start from (A_i, unit vector i), omitting 1. If two bases a,b have gcd g>1, replace their entries (a,u),(b,v) with (a/g,u),(b/g,v),(g,u+v), omitting 1. Reconstruction is invariant. The product of the current bases decreases by the integer factor g at each step, so the algorithm terminates, including equal bases. It uses only gcd and exact division; no integer factorization. Every prime dividing a basis exceeds B. Define active j by sum_i e_ij odd.

For each active j mark it if there exists any other basis b_k (active OR inactive) such that either Jacobi(b_j,b_k)=-1 or Jacobi(b_k,b_j)=-1. Additionally mark it when any chosen odd prime q<=B has Jacobi(b_j,q)=-1, or any other proved multiplicative quadratic character on b_j is negative. Let M be the marked active set. Then there are at least |M| distinct primes p>B with odd v_p(disc F_n). In particular if B=n and M is nonempty, the theorem proves a strictly above-degree witness, without imposing any leading-band or fixed-prime selection hypothesis.

Proof: if either Jacobi symbol on coprime positive odd a,b is negative, BOTH a and b are nonsquares. For the numerator this follows because the symbol of a coprime square is +1; for the denominator it follows by multiplicativity in the denominator and even exponents of a square. Hence a marked active b_j has a prime p of odd valuation. By coprimality that prime occurs in no other b_k. Its valuation in the actual residual product is v_p(b_j) sum_i e_ij, odd; stripping has not changed its valuation in the full product. Distinct marked atoms yield distinct witness primes. The same proof works for a negative quadratic character. QED.

The converse for the exact, stronger (but integer-square-root-based) criterion is elementary: the residual product is square iff every active b_j is an integer square. Thus the Jacobi method is a symbolic certificate, not stronger than an exact square test on the computed atoms. It can use inactive shared factors as probes without assuming that they themselves witness nonsquareness.

## Relation to small local tests and #415

Under #396's exact paper formula, if every local test through B fails, the total product has even valuation at all p<=B. The theorem then supplies an independent route to the remaining obstruction: pairwise Jacobi symbols on the actual above-cutoff integers can detect witnesses even if selected small-prime character rows are identically zero. It also avoids selecting a prime in a band or assuming a bound on the conductor of a quadratic character.

For the actual overlap components H of #415, each basis atom belongs to precisely one component, because every prime of an atom divides exactly those block indices with positive exponent e_ij. The lower bound can therefore be combined componentwise with #415 by taking max of its rank bound and the number of marked active atoms belonging to H, then summing over H. This cannot weaken either lower bound. No claim of dominance over full factored #395 feasibility, over arbitrary characters including these composite probes, or over exact isqrt on the actual atoms.

Strict control relative to odd-prime-only signatures at the above-degree cutoff: n=9, B=9, actual stripped factors 3137311 and 173867969148089866021 are coprime; both have positive symbol at every odd prime <=9, but both directed Jacobi symbols are -1. Hence at least two distinct p>9 have odd discriminant valuation. n=9 is NOT in the third quarter, and the mod-8 characters already detect these factors; it is not a strict improvement over every allowed #415 character. Actual hard n=25, B=25, both directed symbols are -1, certifying two distinct p>25 without external probes (already covered by #415); n=49 gives +1 in both directions, so reciprocal symbols alone are not a complete method. n=81 gives four marked active atoms. These are actual norm controls, not claimed new degree coverage.

## What remains

Universal positivity of the marked count on the hard survivors, or a different contradiction when every active atom is a square, remains unproved. No new hard degree beyond existing certificates, no universal nonsquareness, and no asymptotic claim. Full norms can be enormous; the method is factorization-free but not necessarily computationally practical. The exact square-root criterion demonstrates rather than solves the all-even barrier. Fixed/growing pool escape results are not refuted.

## Verification and handoff

Independent Python 3 / SymPy 1.14.0: 500 factored arithmetic controls (gcd-free reconstruction, disjoint support, exact square criterion and witness-count bound), Euclidean Jacobi compared with SymPy, ten distinct actual integral norms (12 including repeated n=25), each checked by both SymPy resultant and fraction-free Bareiss multiplication determinant. Controls at n=9,25,49,81; cutoffs B=9,25,49,81,2. Lean 4.36.0 now contains `Yamamura.Research.ActualPrivateJacobiWitness`: kernel-checked algebra for one gcd-free replacement step (reconstruction invariance and strict product decrease), a bounded Euclidean Jacobi recurrence, a Bezout coprimality certificate for the two stripped `n=B=9` controls, their small-prime residues, and both reciprocal Jacobi values `-1`. Correctness of the recurrence as the Jacobi symbol, coprime odd valuation transfer, the denominator lemma, and the actual norm/resultant bridge remain unformalized. Local verification: PASS 500 factored arithmetic controls and 10 distinct actual integer norm determinants; PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). Draft under AGENTS.md. First mathematical gap: show positive marked count or force an actual nonsquare active atom for every hard residual degree. No Target/Result/graph/STATUS/route/workflow/verifier edits.

Replay:
    python3 Yamamura/Research/check_actual_private_jacobi.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## Lean verification status

`Yamamura.Research.ActualPrivateJacobiWitness` now compiles under Lean 4.36 and is kernel-checked: gcd-free replacement reconstruction/decrease algebra, kernel-reduced Euclidean Jacobi certificates of the two stripped n = B = 9 controls — reciprocal witnesses −1 in both directions, Bézout coprimality, small-prime residuals, odd-total activity bits. Registered as graph node `actual-private-jacobi-input`. Jacobi nonsquare/odd-valuation transfer and gcd-free splitting theory remain unformalized.
