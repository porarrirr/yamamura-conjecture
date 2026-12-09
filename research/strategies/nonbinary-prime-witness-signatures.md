# Nonbinary edge signatures and a distinct-prime witness lower bound

Refs #1 (target, exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7550420531), #260/#267/#373/#376/#395/#396/#397/#399/#402/#412/#413/#414/#415/#417/#421. Primary role: mathematical research. Reviewed main AGENTS.md, STATUS, root issue, literature, proof graph, failure README and #248's hard-quarter barriers, specified PR metadata, full #396/#397 and relevant #253/#254/#260/#85 notes; latest PR list through #421. No claim of a universal selector. Credit #376/#395 for binary edge/row constraints, #412/#415 for rank/private-prime bounds, #413/#414/#417/#421 for higher Teichmuller cut restrictions, and #397/#402 for exact squareclass compression. The delta below is a finite-abelian-group edge-signature quotient, with a distinct-prime word-length bound and a strict actual nonbinary control. It is not another fixed-band local formula, nor priority on residue-degree or lift filters.

## 1. Actual norms and restricted kernels

For odd n=s^2>1 let L=lcm(1,...,n), A=L F_n, D={d>1:d|n}, R_d=Norm_(Q(zeta_d)/Q) A(zeta_d)>0. The exact discriminant identity gives disc(F_n)=n L^(1-n) product_d R_d, so P=product_d R_d has its rational squareclass. Positivity and nonvanishing follow from conjugate pairing and the known harmonic integral argument. All quantities below are formed from these actual norms, not from a replacement polynomial or an abstract proposed valuation matrix.

Fix any set S of primes (only those dividing P matter), for example all primes p>n. Set K_d(S)=product_(p in S, v_p(R_d) odd) p, the actual restricted canonical squarefree kernel. Let G be a finite abelian group written additively and assign g_p in G to each relevant prime p in S. In particular, for a modulus M coprime to the primes retained, take G=(Z/MZ)^* or any quotient of it, using multiplicative notation, and g_p=p mod M. One may combine arbitrary probe moduli. Then gamma_d=sum_(p|K_d(S)) g_p is the actual kernel signature (in the modular example this is K_d(S) mod M). Importantly, an arbitrary squareclass representative such as #397's E_d or #402's alternating integer cannot be substituted for K_d(S) for nonbinary characters. Its square part must be removed or otherwise accounted for.

For each p let C_p contain the actual odd support A_p={d:v_p(R_d) odd}. We can use any sound p-labelled edge set E_p containing every distinct pair from A_p. For example, require p|gcd(R_d,R_e), optionally intersect sound necessary synchronized collision/Smith tensor filters and the degree-adaptive lifting restrictions. For finite computations retain all actual candidate primes; alternatively enlarge the allowed labels soundly without enumerating primes. No unsupported edges may be deleted.

## 2. Theorem: nonbinary edge quotient and distinct-prime word length

Write i_d(g) for insertion of g at coordinate d of G^D, zero elsewhere. Define the subgroup

    W = < i_d(g_p)+i_e(g_p) : p in S, {d,e} in E_p > <= G^D.

Let Q=G^D/W and bar denote its quotient map. Set gamma=(gamma_d)_d. For each p let T_p={bar(i_d(g_p)):d in C_p}. Let WIT={p in S:v_p(P) odd}. Then

    bar(gamma) belongs to sum_(p in WIT) T_p.                 (1)

In particular:
* If gamma is not in W, an actual prime p in S has odd discriminant valuation.
* Let m be the smallest number of DISTINCT primes from S whose corresponding singleton classes, one per prime, can sum to bar(gamma). (The empty sum is zero.) Then there are at least m distinct witness primes in S.
* Equivalently, if bar(gamma) lies outside the union of all sums of at most k distinct-prime singleton sets, at least k+1 witnesses exist. Enlarge the sets or the subgroup only soundly if using a relaxation.
* A dual certificate is a family of characters theta_d:G -> C^* such that theta_d(g_p)theta_e(g_p)=1 on every eligible labelled edge, while product_d theta_d(gamma_d)!=1. This works for characters of any finite order, not only order two.

Proof: each actual row A_p is finite. Partition it into disjoint unordered pairs and, exactly when |A_p| is odd, one leftover vertex. Every pair is an eligible edge. Its signature contribution is exactly i_d(g_p)+i_e(g_p) and vanishes in Q. Each odd row contributes one leftover class in T_p. Since gamma=sum_p sum_(d in A_p) i_d(g_p) and |A_p| mod2 = v_p(P) mod2, this proves (1). No independence of actual norm primes or assumptions on ramification are used. Distinctness is essential: a prime cannot pay twice in the lower bound. The dual statement follows by applying the character product to the same decomposition. QED.

The result applies to any partition of D into actual conductor blocks by replacing R_d by the corresponding block products and taking sound edges for their actual odd support. For S={p>n}, failure forces a witness above n without invoking prime distribution or assuming that a small prime unit witness exists. #396 can certify and remove small-prime rows; #397/#402 give squareclass representatives from which the restricted canonical kernels can be extracted. The theorem itself does not bound the cost of canonical squarefree-kernel extraction. This is a genuine limitation, not a factorization-free higher-character theorem.

The quotient G/G^2 (multiplicative notation) recovers binary quadratic signatures, but a nontrivial element of G^2 can be lost by that quotient. Our test can therefore strictly strengthen the same-probe binary edge test. It is not asserted to dominate every possible choice of binary probes or all factored parity tests: once all K_d are explicitly known, their product parity is already decidable. Its mathematical purpose is to combine independently derived partial kernel congruences and sound collision restrictions without throwing away the higher-order information in #413/#414/#417/#421.

## 3. Strict actual control at a prime above the degree

Take n=25, D={5,25}, cutoff 25. Exact integral resultant computations (with a second multiplication determinant calculation) give

    R_5 = 190931597432564052723795060082985810162201
        = 11 * 31^2 * 751 * 24050371891816688236678350611883781,
    gcd(R_5,R_25)=1.

The checker proves primality of the displayed factors by recursive full-factorization Lucas certificates; SymPy factorization of p-1 is only a certificate generator, not the primality justification. The restricted kernel at d=5 is K=18061829290754332865745441309524719531. Neither norm is divisible by 97. Choose the 32-primary group in (Z/97Z)^*, with label g_p=p^3 mod97. Both restricted quadratic signatures are +1: K=86 mod97 and the upper norm after stripping all primes <=25 is 53 mod97; both have Euler power 48 equal to 1. But K^3=27 mod97, not 1. The actual gcd is 1, so no cross edge is allowed, and W is trivial. The nonbinary quotient certifies an actual odd valuation prime >25 even though the binary signature vector for this same probe is zero. It suffices to know this one nontrivial coordinate; the upper canonical kernel need not be factored to apply this certificate. This is strictness for the specified probe, not novelty of the nonsquareness of n=25 or superiority to the private-factor test #235.

## 4. Independent actual hard-degree control beyond #399

For s=80265=3*5*5351, n=6442470225, k=32, the third-quarter inequalities hold exactly. This is beyond #399's endpoint s=61304. No claim of priority over other coverage. Let p=19, q=5, r=n/25=257698809. We have p not dividing n, e=7, m=7. Write h=H_7/X mod19. Exact polynomial modular powering gives

    gcd(h,X^r-1)=gcd(h,X^n-1)=X+3.

The only singular nonidentity root has order 9. Its lift modulo 361 is z=54. Put b=19^6. The two nonvanishing denominator layers of 19^7 F_n(z) modulo 361 give

    sum_(j=1)^7 z^(19^7*j)/j = 342 mod361,
    19 sum_(j<=136,19 not dividing j) z^(b*j)/j = 171 mod361,
    19^7 F_n(z) = 152 = 8*19 mod361.

The checker independently groups all surviving coefficients into the single prefix sum at b. Thus the actual valuation at the unique singular root is exactly 1 and every other root is a unit, so v_19(P)=1. Also the degree prime q=5 is in band 1, hence its local class is square, and 19 has even order 2 mod5 despite being a quadratic residue there. This independently tests the higher-order support filter (already implicit in the residue-degree argument and concurrent #413/#417): any 5-multiple conductor has even 19-valuation; the q-free odd row cannot be cancelled. The full gcd calculation independently verifies the entire row, without using this filter. This is a pointwise degree certificate, not a proof of general existence and not claimed as a consequence of a new local formula.

## 5. Verification and remaining obstruction

Local Python 3.13 / SymPy 1.14 exact checker PASS: two integer norm/resultant versus Bareiss multiplication-determinant comparisons, recursive Lucas certificates, the strict nonbinary residue control, two full polynomial gcds, independent Teichmuller lift enumeration and two valuation-layer evaluations. No giant full norm for s=80265 was computed. Exploratory above-degree searches at n=12321,25281 and 106929 did not find the sought strict higher-order private prime in the scanned ranges; one larger scan timed out, not used as evidence. The checks above do not prove universal coverage.

Lean 4.36.0 now contains `Yamamura.Research.NonbinaryPrimeWitness`: kernel-reduced inverse checks, the two hard-degree valuation layers and their independent prefix regrouping, Teichmüller-lift power data, hard-band arithmetic, the strict kernel residues, and the displayed norm factorization shape. The finite-set parity-pairing theorem in an arbitrary finite abelian group, the actual resultant/norm bridge, polynomial gcd certificates, Lucas primality certificates, and coprimality of the two `n=25` norms remain unformalized. Local verification: PASS Python exact checker; PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4204 build jobs plus kernel replay and audit). Replay:

    python3 Yamamura/Research/check_nonbinary_prime_witness.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

First mathematical gap: for each prescribed residual hard degree, produce a nonzero actual quotient signature, or a violation of another independent actual kernel constraint. No proof that the signature is nonzero for every degree, no bound excluding all-even kernels, no GRH claim, and no closure of the target or new exhaustive finite frontier. Target/Result/graph/STATUS/route/workflow/verifier unchanged.

## Lean verification status

`Yamamura.Research.NonbinaryPrimeWitness` now compiles under Lean 4.36 and is kernel-checked: binary modular exponentiation with kernel-reduced inverse tables modulo 361 = 19² and 19 for the s = 80265, p = 19 control layer sums. Registered as graph node `nonbinary-prime-witness-input`. Nonbinary edge quotient theory, canonical kernel extraction, and actual witness bridges remain unformalized.
