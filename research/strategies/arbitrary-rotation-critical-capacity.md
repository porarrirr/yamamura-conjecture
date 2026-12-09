# Arbitrary rotation capacity for actual large-prime harmonic collisions

Refs #1 (target/exploration, scope comment 7550650229), #76/#83/#84/#91/#253/#254/#279/#395/#396/#397/#420/#421. Primary role: mathematical research. This generalizes the full-subgroup rotation condition of #76/#253/#254, not their prime existence conclusion (which remains open). No change to Target, Result, graph, route or verifier. Latest metadata reviewed through #421.

## 1. Exact arbitrary-rotation interpolation theorem

Let n>1 be odd, p>n prime, K an algebraic closure of F_p, and f=1+sum_{h=1}^n X^h/h, the reduction of the actual rational harmonic polynomial. Write S={z in mu_n minus {1}: f(z)=0}. Let A={a_1,...,a_k} be any nonempty subset of mu_n, with no subgroup assumption. Define

    D_i=prod_{j!=i}(a_i-a_j),
    T_A(X)=sum_i (X-a_i)^(k-1) f(X/a_i)/D_i.

Then T_A is a polynomial of exact degree n. For any y in mu_n minus A, the following are equivalent:

* y belongs to every a_i S;
* T_A has multiplicity >=k+1 at y.

In this case the multiplicity is exactly k+1. Consequently

    (k+1) |intersection_{a in A} a S| <= n.                  (1)

Equivalently for arbitrary nonempty B,C contained in mu_n with B*C contained in S,

    max((|B|+1)|C|,(|C|+1)|B|) <= n.                        (2)

Proof. Lagrange interpolation of Z^j at the distinct a_i gives sum_i a_i^j/D_i=0 for 0<=j<k-1 and 1 for j=k-1. (Compare the coefficient of Z^(k-1) in the interpolation formula.) Hence sum_i (X-a_i)^t/D_i=0 for 0<=t<k-1. For j>=1 the coefficient of X^(n+j) in T_A vanishes: expand (X-a_i)^(k-1) and f(X/a_i). Every contributing term is a scalar times a_i^(l+t)/D_i with h=n-l and l+t=k-1-j, since a_i^n=1. This exponent is below k-1; all such moments vanish. Thus degree <=n. This separate argument is necessary in characteristic p, where differentiating alone need not detect high degree.

Let f_i(X)=f(X/a_i). Its derivative is (X^n-1)/(X-a_i). By the vanishing moments and product rule, for 0<=j<=k-1,

    T_A^(j)=(k-1)!/(k-1-j)! * sum_i (X-a_i)^(k-1-j) f_i(X)/D_i.

The source term in differentiating the right side is a multiple of sum_i (X-a_i)^(k-2-j)/D_i and vanishes whenever j<k-1. At the last differentiation, partial fractions give

    T_A^(k)=(k-1)! * (X^n-1)/prod_i (X-a_i).                (3)

Indeed sum_i 1/(D_i(X-a_i))=1/prod_i(X-a_i), by multiplying through and evaluating at every a_i. The right side of (3) is a polynomial of degree n-k with nonzero leading coefficient, so T_A has exact degree n.

At y outside A in mu_n, simultaneous f_i(y)=0 implies the first k derivatives starting at order zero vanish; (3) also vanishes. Its derivative at y is (k-1)! n y^(n-1)/prod_i(y-a_i), nonzero. Conversely the first k derivatives form, up to invertible row factorials and column D_i, the Vandermonde matrix on y-a_i with exponents 0,...,k-1 in reverse order. Their vanishing implies all f_i(y)=0. As y is outside A, all y/a_i are nonidentity. The case k=n has no eligible y; otherwise k+1<=n<p, so ordinary derivatives detect exact multiplicity. The degree gives (1). For (2) apply (1) with A=B^(-1) and intersection containing C, and swap B,C. QED.

The theorem applies to every p>n and all rotation sets at the fixed degree n, including nonsplit rotations defined over finite extensions. It neither assumes nor asserts statistical independence of actual primes.

## 2. Joint conductor constraints and squareclass interface

Let L=lcm(1,...,n), R_d=Res(Phi_d,L f_Q)>0 for the original rational harmonic polynomial f_Q, d>1 dividing n. At p>n, L is a unit and the reductions of all Phi_d are separable and mutually coprime. S is precisely the union of the singular Frobenius orbits in these conductors. If a candidate orbit configuration U (or a subset U of the true singular set) violates (1) with S replaced by U for ANY A, then it cannot occur. This is a constraint on actual harmonic roots; the proof does not replace the norms by an abstract row model.

Taking A=mu_l for l|n recovers the full-fibre bound (l+1)*|full-fibre roots|<=n, in particular the #254 joint budget for orbits with lifting defect divisible by l. The arbitrary-set version can also detect intersections involving partial fibres, or several conductors whose individual lifting defects are different.

For an odd square n, the rational discriminant squareclass is [prod_d R_d]. If its squareclass is trivial, at each p>n the odd-valuation conductor row is even, and every marked conductor contains at least one singular Frobenius orbit. Refine the feasible-row test of #395 by attaching a choice of an actual cyclotomic orbit to each marked column (and include all singular roots known from other exact computations). Discard a choice whenever any rotation intersection of its union violates (1). Monotonicity of intersections makes this safe even if the chosen union omits other singular roots. If no choice for an even row survives, that row cannot cancel a known odd valuation. In particular, if a prime has an odd valuation on a known lower block and every possible odd complementary row is ruled out, it is a genuine discriminant witness. For the #397/#402 compressed integer the same odd total row gives an odd valuation. This is an additional uniform support obstruction on the large-prime branch of the proof; no proof that such an obstruction occurs for every residual degree is obtained.

## 3. Exact arithmetic controls and strictness scope

Standalone Python 3 / standard library checker PASS: 491 polynomial identities and direct common-root/multiplicity comparisons, 31 actual common roots counted. In particular n=25,p=31 has actual singular roots 2,4, both of order 5, and shifts 16,8 give a common root y=1 with exact multiplicity 3 in T_A. At hard n=441,p=883 the actual split singular root 780 is recovered (already known); no new degree frontier.

Strictness for the orbit-configuration relaxation: hard n=49,p=197 (split), choose a primitive 49th root z and the candidate U={z^i:1<=i<=22}. The candidate has 3 order-7 and 19 order-49 roots. All Frobenius orbits are singleton, their lifting defects are one, and the #254 count 2*22<=49 holds; higher common-defect budgets are vacuous. But |U intersect z U|=21, so A={1,z} gives 3*21>49. This excludes the specified root configuration, not an assertion that either actual norm has those singular roots, nor that the corresponding two-column row is excluded for every orbit choice. It proves strictness on root configurations, not a strict enlargement of the known set of solved degrees. The checker includes this explicitly hypothetical control, separately from actual harmonic evaluations.

## 4. Verification and remaining proof obligation

Lean 4.36.0 now compiles `Yamamura.Research.ArbitraryRotationCapacity`: kernel-checked capacity monotonicity/rectangular comparison, strict hypothetical configuration inequality, exact positive hard-control dimensions, and replay dimensions. Lagrange moments, high-degree cancellation, derivative identities, root multiplicity, and actual norm bridge remain unformalized. Local verification: PASS exact Python checker (491 polynomial identities/direct multiplicity comparisons, 31 actual common roots, strict configuration control); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (18254 build jobs plus kernel replay and audit). Draft under AGENTS.md. First remaining formal goal: formalize the Lagrange moment identity, high-degree cancellation, derivative identities and root multiplicity bound. The Python replay tests split/base-field rotations, not arbitrary nonsplit extensions; the proof handles arbitrary algebraic closure points independently.

    python3 Yamamura/Research/check_arbitrary_rotation_capacity.py
    lake exe cache get
    lake env lean Yamamura/Research/ArbitraryRotationCapacity.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

First unresolved mathematical goal: prove that for each residual odd square some p has an odd actual total valuation or nonsquare unit. The arbitrary rotation obstruction cannot exclude empty singular sets, fully split sparse cancellations, or globally square actual norm product by itself. No complete proof, universal selector, GRH-only result or new solved degree is claimed.

## Lean verification status

`Yamamura.Research.ArbitraryRotationCapacity` now compiles under Lean 4.36 and is kernel-checked: capacity monotonicity, rectangular capacity `b·c + max(b,c) ≤ n` from both directional budget hypotheses, and strict configuration dimensions. Registered as graph node `arbitrary-rotation-capacity-input`. Lagrange moments, high-degree cancellation, derivative identities, and the actual norm bridge remain unformalized.
