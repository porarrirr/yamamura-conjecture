# Sparse negative local characters force above-degree squarefree mass

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7550397634)), #202/#248/#283/#354/#368/#372/#378/#384/#387/#388/#391/#392/#396/#397/#402–#404/#411/#412/#415/#418/#419. Primary role: mathematical research, target/exploration. Latest metadata examined through #419. Credit #404 for the all-positive actual-kernel Burgess argument, #397/#402–#404 for compressed cut representatives, #373 for actual Smith tensor indices, #411 for the half-fibre product identity, and #412/#415 for rank/collision budgets. The delta is an unconditional conductor lower bound when negative local characters are present but have bounded reciprocal mass, and the resulting quantitative lower bound for the actual above-degree odd-valuation radical against compressed cut budgets. It does not rely on the unproved universal witness-selection step.

## 1. Actual integers, not auxiliary Band-2 conductors

Let n=s²>1 be odd, L=lcm(1,...,n), A=L F_n, D={d>1:d|n}, R_d=Res(A,Phi_d)=|Z[zeta_d]/(A(zeta_d))|. All R_d are positive: conjugate pairs yield positive norms, and no evaluation vanishes since Re F_n(z)>0 for nonidentity nth roots (see #396/#341). They are odd: if 2^e<=n<2^(e+1), A mod 2 = X^(2^e), and the cyclotomic factors have constant 1. The discriminant has exactly the squareclass of prod R_d since n and L^(n-1) are squares and the discriminant sign is positive.

For a positive integer b, write b^> for b stripped of every prime <=n, and sf(b) for the positive squarefree kernel. For B subset D put
  R_B=prod_(d in B) R_d, K_B=sf(R_B^>), W=K_D.
Thus W is exactly the product of all primes >n of odd actual discriminant valuation. If W>1, a witness above degree exists, irrespective of what happens at small primes.

For odd p<=n define c_p(B)=(K_B/p)=(R_B^>/p), always ±1. This corrected signature is computable from actual valuation and normalized-unit data, not by ignoring small singularities: if u_p=R_B/p^v_p(R_B), then R_B^> mod p equals
  u_p * prod_(q<=n,q!=p) q^(-v_q(R_B)) mod p.
Use #391/#396's conductor orbit filtration and wild unit formula for these inputs, conditional on their paper local bridges, or compute the exact norm independently. No local-depth hypothesis is needed for the following theorem. Define the sparse negative mass
  t(B)=sum_(3<=p<=n, c_p(B)=-1) 1/(p+1).
The correction is essential when individual small valuation rows are odd. This construction also works without assuming the global discriminant square.

## 2. Uniform Burgess theorem with sparse negative mass (unconditional)

Theorem. Fix 0<=t0<1/2 and 1<c<4 exp(1/2-t0). There exists N0(t0,c) such that for every integer n>=N0 and every odd squarefree K>1 whose prime factors exceed n, if
  sum_(odd p<=n, (K/p)=-1) 1/(p+1) <= t0,
then K>n^c. In particular this applies to K_B whenever its corrected signature is nontrivial and t(B)<=t0. A nontrivial signature is sufficient, not necessary, for K_B>1.

Proof. Suppose 1<K<=n^c. Let Delta=K if K=1 mod4 and 4K otherwise, the positive fundamental discriminant. The primitive nonprincipal quadratic character chi=(Delta/.) has cubefree conductor Delta<=4n^c; on odd integers it is (K/.). Choose fixed u with max(1,c/4)<u<exp(1/2-t0)<2 and X=floor(n^u). Work only with odd integers <=X, of which there are X/2+O(1), so no condition on chi(2) is necessary.

Every odd non-n-smooth integer <=X has exactly one prime factor >n, of exponent one, because X<n². The number of such integers is
  sum_(n<p<=X) (X/(2p)+O(1)) = (X/2)(log u+o(1))
by the prime reciprocal Mertens theorem and pi(X)=o(X).

For each negative odd prime p<=n the number of odd integers <=X with odd p-adic valuation is exactly the alternating sum of odd-multiple counts at p,p²,... . The main term is
  (X/2)(1/p-1/p²+...) = X/(2(p+1)),
and the error is O(1+log X/log p), uniformly. Summing these errors over all p<=n gives O(pi(n) log X)=O(n)=o(X) for the fixed u>1. The same error bound therefore holds for ANY moving negative-prime set.

Every remaining odd integer is n-smooth and has even exponent at every negative prime, hence chi=+1. All other odd integers have chi>=-1 (including zeros from large prime factors). A union bound now gives
  sum_(m<=X, m odd) chi(m) >= (X/2)(1-2 log u-2t0+o(1)).
The right side is a fixed positive fraction of X, uniformly for all K in the stated range. But the left side equals S(X)-chi(2) S(floor(X/2)), with S(Y)=sum_(m<=Y)chi(m). For cubefree conductor the classical Burgess bound, for integer R>=2 and eps>0, is
  |S(Y)| <<_(R,eps) Y^(1-1/R) Delta^((R+1)/(4R²)+eps).
Choose R sufficiently large that u>c(R+1)/(4R), then eps sufficiently small that -u/R+c(R+1)/(4R²)+c eps<0. Both terms are o(X), uniformly for Delta<=4n^c, a contradiction. QED.

External dependency: classical Burgess inequality for primitive characters of cubefree modulus; e.g. the abstract of https://arxiv.org/abs/2511.17778 states the precise form. The elementary prime reciprocal Mertens asymptotic is used only at fixed u. No GRH, no moving-modulus PNT, no inference from density in n. The threshold N0 is not made numerical here. At t0=0 the exponent approaches 4 sqrt(e), agreeing with #404's all-positive estimate. For strictly positive t0 this covers signatures NOT covered by the all-positive hypothesis, even when there are many negative primes with small reciprocal mass. For example t0=0.1 permits every fixed c<5.96729879... . This is not a claimed improvement to the classical least-nonresidue exponent itself.

## 3. Direct above-degree witness lower bound from actual compressed cuts

Let J_B denote the alternating invariant-factor quotient of the actual direct sum of conductor modules (J_empty=1), as in #402–#404. Thus J_B is an integer of the same squareclass as R_B. One may instead use the larger E_B of #397 or R_B itself. Let Z_de=|C_d tensor_Z C_e| for the actual conductor modules C_d. Define the integer budget
  C_B^* = gcd(J_B^>, J_(D minus B)^>, prod_(d in B,e not in B) Z_de^>).
An empty product is 1. The tensor factor may be omitted for a weaker budget. The gcd and small-prime stripping do not require factoring the large integers.

For every B,
  K_B | W C_B^*.
Indeed if a prime p|K_B does not divide W, its exponent in the complementary norm is odd. Thus p divides both alternating representatives and some actual cross tensor: choose a conductor of odd valuation on each side, whose p-primary cyclic summands have a nonzero tensor. This proves the inclusion prime by prime because K_B is squarefree. It holds at all n without any square hypothesis.

Consequently if B has K_B>1 and sparse mass t(B)<=t0 then, for n>=N0,
  W > n^c / C_B^*.
In particular C_B^*<=n^c forces W>1. Unlike #404's dichotomy for the full kernel alone, this certificate can use a proper block with nonzero small-prime characters and forces an ABOVE-degree witness even when the entire product is locally square at every p<=n. It remains a sufficient pointwise condition, not a proof that every hard n admits such a cut.

Joint version: let U be an r-dimensional (r>=1) binary space of conductor subsets on which the corrected odd-prime signature map is injective. Let h=2^(r-1), M=#{0!=x in U:t(B_x)<=t0}, and
  P_U=prod_(p>n detected by a nonzero parity functional on U) p,
  C_U=lcm_(0!=x in U) C_(B_x)^*,
  G_U=(prod_(0!=x in U) C_(B_x)^*)^(1/h).
Every nonzero x has K_(B_x)>1 by injectivity, and at least >n by roughness. The #411 half-fibre identity
  prod_(0!=x in U) K_(B_x) = P_U^h
holds because each nonzero binary prime functional takes value 1 exactly h times. The theorem in Section 2 gives
  P_U > n^E, E=(2^r-1+(c-1)M)/h.
Also P_U divides W C_U: choose one cut detecting each p not in W. More sharply at the product level,
  prod_(0!=x in U) K_(B_x) | W^h prod_(0!=x in U) C_(B_x)^*,
because each witness prime occurs on either zero or exactly h of the cuts, and all non-witness occurrences are covered by the corresponding budgets. Thus
  W > n^E / min(C_U,G_U).
The independent rank bound P_U has at least r distinct prime factors also holds, since their parity functionals separate U. Neither estimate is asserted to dominate the other universally. For instance with r=2 and all three nonzero cuts sparse at t0=0.1, E can be any value below 1.5*4 exp(0.4)=8.950948...; this can be stronger than a rank-only n² threshold. One may use different fixed thresholds for different cuts by summing the corresponding individual log lower bounds, provided their N0 bounds hold.

The number M is controlled by the actual corrected local signature rows: if T=sum_(odd p<=n whose signature is nonzero on U)1/(p+1), then sum_(x in U)t(B_x)=hT. For t0>0, the number of cuts of mass >t0 is <=hT/t0, yielding M>=2^r-1-hT/t0 (take the maximum with zero). This does not imply T is bounded uniformly for the actual harmonic polynomial. The theorem is a weighted local-character enhancement, not a new rank or max-cut identity.

## 4. Independent arithmetic replay and scope

Python 3.13.5 / SymPy 1.14.0: 200 finite exact character-sum / odd-valuation-count controls and 500 half-fibre / collision divisibility controls passed. Four actual integer cyclotomic norms (n=25,49) computed with independent Bareiss multiplication determinants and SymPy resultants; corrected unit character residues checked at every odd prime <=n. At n=49, bit lengths 427 and 2998, gcd=1, the masses of the two individual factors and their product are respectively 1/8, 2/15, 11/120. The corrected odd-prime signature has rank two. At n=25 the masses are 127/504, 3/8, 79/126. These are arithmetic controls of already solved degrees, not a claim that the asymptotic N0 applies at those n or that new degree coverage is certified. The synthetic profiles only test algebraic identities, not the actual harmonic hypotheses.

Lean 4.36.0 now compiles `Yamamura.Research.SparseLocalCharacterMass`: kernel-checked finite character minorant, divisibility cut-mass inequality, exact hard-degree dimensions of the actual controls, and replay dimensions. Odd-multiple asymptotics, Mertens/Burgess analytic estimates, sparse-height theorem, actual cut inclusion, Smith/collision-budget bridge, and concrete character application remain unformalized. Local verification: PASS exact Python/SymPy checker (200 finite character controls, 500 half-fibre/collision controls, four exact actual harmonic norms at `n=25,49`); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. Draft under AGENTS.md. First remaining formal goal: formalize odd-multiple counting and actual cut inclusion; the imported analytic theorems remain substantive formal obligations. Replay:
  python3 Yamamura/Research/check_sparse_local_character_mass.py
  lake exe cache get
  lake env lean Yamamura/Research/SparseLocalCharacterMass.lean
  python3 -m unittest discover -s tests
  python3 scripts/verify.py

## 5. Remaining exact mathematical gap

The new theorem excludes sparse-character actual cut configurations whose compressed collision budgets are below the displayed power thresholds, and gives quantitative lower bounds on the odd valuation radical rather than only a witness count. However no proof is given that each residual hard degree has a nontrivial sparse cut, nor that the actual collision budgets obey the required upper bounds. Rank zero, K_B=1, dense negative signatures and unrestricted above-degree collision mass remain. In particular it does not resolve the case where every K_B is 1, or a square full product with large common support. No newly excluded individual degree or universal proof claimed. No change to Target, Result, graph, route, STATUS, workflows or verifier.

## Lean verification status

`Yamamura.Research.SparseLocalCharacterMass` now compiles under Lean 4.36 and is kernel-checked: finite character minorant `∑ sign ≤ ∑ χ` and cut mass from divisibility `K ∣ W·C ⇒ K ≤ W·C` — the first formal goals. Registered as graph node `sparse-local-character-input`. Actual cut inclusion, odd-multiple counts, and the Burgess/Mertens analytic bridges remain unformalized.
