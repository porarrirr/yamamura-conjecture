# Small-quotient valuation filtration and normalized-unit selection in arbitrary bands

Refs #1 (target/exploration; scope comment 7549204613), #202/#214/#218/#248/#283/#354/#368/#371/#372 and #116/#121/#333/#345. Primary role: mathematical research. Reviewed current main (exploration, no selected route) and PR metadata through #372. Credit the prior band compression, arbitrary-depth digit methods, odd-orbit parity, and ramified fibre lemma. The delta here is a factorization-free GCD filtration for *all* singular depths and its deflated complement norm at small degree, with a ramified/odd-orbit variant. This is not a pointwise prime-selection proof.

## 1. Setup

Let n=s² with s odd, p odd, p^e<=n<p^(e+1), e>=1, m=floor(n/p^e), a=v_p(n), P=p^a, r=n/P. Put B=p^e F_n in Z_p[X], G_r=(X^r-1)/(X-1), H=sum_(i=1)^m X^i/i in F_p[X], and K=mH (monic of degree m). The reduction of B is H^(p^e), so its nonidentity tame singular roots are exactly the roots of

    h_1=gcd(G_r,K).

This is a squarefree monic polynomial of degree at most m-1 (the root zero of K is not a root of G_r), computable from G_r mod K via binary geometric sums (#202). No factorization or primitive conductor list is required. In a splitting unramified extension the tame rth roots lift uniquely. All valuations below use v(p)=1.

## 2. Exact singular filtration

For every j>=1 define h_j as the monic product of the distinct nonidentity tame residue roots whose unique lift z has v(B(z))>=j. These are Galois stable and h_(j+1)|h_j. The actual evaluations at these roots are computed modulo p^(j+1) as follows.

Take any monic integral lift of h_j and the finite free ring R=(Z/p^(j+1))[X]/(lift h_j). Its reduction is finite etale because h_j is squarefree. Starting at x=X mod lift, apply the Newton map

    t -> t*(1-(t^r-1)/r).

The inverse of r exists and t^r-1 starts in pR. The error squares at every iteration by the binomial expansion, so after ceil(log2(j+1)) iterations t^r=1 exactly in R. This is the unique root-of-unity lift congruent to x; after unramified splitting it is precisely the componentwise tame lift. Evaluate

    B(t)=p^e + sum_(1<=u<=n) p^(e-v_p(u))*(u/p^v_p(u))^(-1)*t^u

in R. Only u divisible by p^max(0,e-j) need be retained, since other coefficients vanish mod p^(j+1). Horner on t^p^max(0,e-j) bounds the number of terms by floor(n/p^max(0,e-j)) < p^(j+1) whenever e>=j, and by n<p^(j+1) otherwise. Divide its canonical coefficient representatives by p^j (all divisible, since the split evaluations vanish and the etale splitting is faithfully flat), then reduce modulo p. Call this polynomial W_j, of degree < deg h_j. Precisely,

    h_(j+1)=gcd(h_j,W_j).

Proof: at each split residue root, W_j evaluates to B(z)/p^j mod p, independent of the chosen monic lift. Vanishing is exactly valuation >=j+1. Thus the recursion does not assume simple harmonic roots, distinct deeper digits, or first-order nonvanishing. It also handles mixed depths in one polynomial. Nonzero critical evaluations imply termination (known separability of F_n suffices for nonidentity actual nth roots).

In the unramified case a=0, the exact valuation of the normalized critical product C_n=prod_(z^n=1,z!=1) B(z) is

    V = sum_(j>=1) deg h_j.

Indeed each root of finite valuation v contributes one in exactly v layers. Frobenius degree is automatically included as the number of conjugates. Consequently deg sums modulo 2 give the true discriminant valuation parity since disc(F_n)=n*p^(-e(n-1))*C_n, and a-e(n-1) is even for odd square n.

## 3. Normalized unit without a degree-r determinant

For each nonempty layer set E_j=h_j/h_(j+1). The product of normalized residue evaluations of exact valuation j is Res(E_j,W_j), a nonzero F_p element; monicity fixes the orientation. All determinants here have degree at most m-1. The nonsingular complement is C=G_r/h_1, with degree c=r-1-deg h_1. Its contribution is Res(C,H), because B mod p=H^(p^e) and Frobenius fixes the scalar result in F_p.

Compute Q=G_r mod (K*h_1). As both G_r and K*h_1 are multiples of h_1, Q/h_1 is an exact polynomial and equals C mod K. Therefore

    U_0 = m^(-c)*(-1)^(cm)*Res(K,Q/h_1)
    U = U_0 * product_(j>=1) Res(E_j,W_j).

This uses resultant reciprocity and reduction modulo the monic K; it does not assume H separable. The geometric remainder has modulus degree <=2m-1 (rather than r-1), and the final complement determinant has degree m. Empty layer norms are 1. In the unramified case U is exactly the residue of p^(-V) C_n, not just a character approximation. The actual local class is nonsquare iff V odd or U^((p-1)/2)=-1. Multiplication by the square n*p^(-e(n-1)) leaves it unchanged.

## 4. Odd-degree filter and actual single-coordinate witnesses

For parity alone we need not lift even-degree factors at all. Let D=deg h_1; compute h_odd as the monic lcm of gcd(h_1,X^(p^f)-X) over odd 1<=f<=D, using repeated modular Frobenius. An irreducible factor of degree d divides X^(p^f)-X exactly when d|f; consequently h_odd consists of exactly the odd-degree factors. Starting the recursion with h_odd yields the same valuation parity, because omitted orbit valuations are d times an integer with d even.

For a=0 and any d|n, d>1, the parity of v_p(Res(Phi_d,L F_n)) is the sum modulo 2 of deg gcd(h_j,Phi_d mod p). The factor L/p^e is a p-adic unit. This follows by restricting the root count to the primitive dth roots; no assumption of private integer primes is made. In particular if the odd filter consists of exactly one irreducible polynomial of degree f odd with root order d, and the first divided digit is coprime to it, the actual valuation row is the d-coordinate unit vector. For n=s², the root-order condition is d|s² (equivalently product of prime powers ell^ceil(v_ell(d)/2)|s), not necessarily d|s. This recovers the type of witnesses in #368 and #371 for nonsplit and split roots alike.

## 5. Ramified shallow extension and deep even orbits

For a>0 put tcap=e-a+1. By #372's general fibre coefficient argument B(z xi)=B(z) mod p^tcap O for xi^P=1, z^r=1, since each exponent not divisible by P has coefficient divisible by p^tcap. If v(B(z))<tcap, each ratio is a principal unit in the splitting field. The complete Galois-stable ratio product is in 1+pZ_p and is square (p odd).

If v(B(1))<tcap and h_tcap=1, all fibres are shallow, and the critical product has the local square class of the tame product prod_(z^r=1,z!=1) B(z): the multiplicity P is odd and the omitted identity factor has exponent P-1 even. Its exact valuation is

    P * sum_j deg h_j + (P-1)*v(B(1)).

The preceding U is then the normalized unit character of the actual critical product (the identity unit has even power; raising to P leaves its residue unchanged). Thus the same two tests decide the local discriminant class.

For parity only, it suffices that the *odd-filter* h_tcap be 1 and the identity evaluation be shallow; even-degree fibres may be arbitrarily deep. Indeed for each even-degree tame orbit the product over the wild roots above one tame root belongs to its unramified field (invariance under the wild splitting Galois group). It is integral and has integral valuation. Norming over the even-degree orbit gives even valuation without a depth bound (#116/#121). For shallow odd orbits the odd P multiplies the valuations, so the odd-filter degree sum is exact modulo 2. This argument does not give the unit sign of a deep even orbit. No conclusion is drawn if a required odd or identity fibre exceeds the cutoff.

## 6. Precise remaining existence statement

For every hard odd square n, it is sufficient to find an odd prime p<=n, with e determined by p^e<=n<p^(e+1), satisfying at least one of:

* p does not divide n: the finite h_j filtration has odd total degree sum, OR its explicit U has negative quadratic character;
* p divides n: the all-orbit shallow test succeeds and has either witness, OR the odd-only shallow test succeeds with odd degree sum.

This is a concrete low-degree polynomial/prime selection problem, not a proof of its universal validity. The first case is exact for that prime; the second leaves deep ramified cases open. In particular the assertion with p<=n is sufficient, not claimed necessary. Unit tests at nonsingular primes and deep singular primes must both be retained: #248's n=49 barrier excludes a singular-prime-only proof in the small-prime range, and its fixed-prime-set obstruction excludes any finite fixed list. The filtration reduces the local computation, not the pointwise existence bottleneck. No GRH is invoked. #283's conditional estimates do not establish this moving-band selection.

## 7. Verification and handoff

Exact BigInt replay of the committed JavaScript in hosted V8: 75 full valuation AND unit-character comparisons against an independent integer multiplication determinant (five odd squares 9,25,49,81,121, odd primes <=n up to 113), 75 odd-filter parity comparisons, five ramified full comparisons. There is one singular pair in these small controls. Five additional depth-two split controls s=87,115,205,225,325 verified against independent full coefficient sums at scalar Teichmuller roots; the independent checks there verify valuation, not the unit character. Five large examples from #368/#371/#372 re-evaluate the exact witness, including nonsplit and ramified cases; no priority/new global coverage claim. The script caps replay depths at 40 (throws, not silently drops); this is not a mathematical cap.

Lean 4.36.0 now compiles `Yamamura.Research.OddOrbitGcdFiltration`: kernel-checked filtration sum step, even/odd fibre parity arithmetic, exact pure-wild control dimensions, and replay dimensions. Finite-etale coefficient division, Newton root-of-unity lifting, arbitrary-depth GCD filtrations, resultant valuation/unit integration, wild coefficient-minimum filtration, and actual norm bridge remain unformalized. Local verification: PASS committed Node replay (75 exact valuation/unit comparisons, 75 odd-filter parity comparisons, 5 direct depth-two controls, 5 large witness replays, four pure-wild controls); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. No sorry, no graph promotion, no Target/Result/STATUS/route/verifier changes. Draft per AGENTS.md.

First unresolved formal goals: compile the elementary core; then prove coefficient division in the finite etale quotient and Newton lifting, followed by exact norm residue and deflated complement identities. Pin #202/#372 dependencies in a temporary integration checkout.

    node Yamamura/Research/check_odd_orbit_gcd_filtration.js
    lake exe cache get
    lake env lean Yamamura/Research/OddOrbitGcdFiltration.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## 8. Concurrent work through #390: exact wild parity by a second GCD filtration

After the independent initial construction, review of the concurrently opened PRs through #390 revealed substantial overlap. Credit #378 for adaptive factorization-free tame strata, #374/#380 for conductor-wise shallow parity, #387 for small Teichmüller matrices, complement deflation and a stronger ramified cutoff, #384 for fractional-depth estimates, and #388 for the all-depth wild normalized-unit theorem and Eisenstein weighted minimum. The initial Sections 1–6 are an independent replay/alternative formulation, not a separate priority claim. The following composition gives a factorization-free **all-depth wild** minimum filter, without requiring individual tame irreducible factors.

For p|n let g=gcd(X^r-1,K), including identity if singular. Every nonsingular tame root has B(z xi) a unit for every wild root xi, as their reductions coincide. For each wild order p^l (1<=l<=a), put E=phi(p^l), J(T)=Phi_(p^l)(1+T). It is monic Eisenstein of degree E. For a tame root z define c_i(z) by the remainder

    B(z(1+T)) mod J(T) = sum_(0<=i<E) c_i(z) T^i.

By #388, w(z)=min_i(E*v_p(c_i(z))+i) is the valuation of the wild norm over the unramified field; the minimum is unique since the weights have distinct residues modulo E. In particular it is an integer. It is not in general even.

Compute all w(z) simultaneously by the following double filtration, starting with the squarefree g. At stage v>=0, let g_v contain exactly the roots for which all E coefficients are divisible by p^v. In the finite etale quotient modulo p^(v+1) of any monic lift of g_v, Newton-lift the class X to its unique rth root t. Reduce the actual polynomial B(t(1+T)) modulo J(T) at this precision, divide each coefficient by p^v and reduce mod p, obtaining W_(v,i)(X). Division is well defined since all component coefficients vanish modulo p^v on the surviving etale quotient.

Put g_(v,0)=g_v and sequentially

    g_(v,i+1)=gcd(g_(v,i), W_(v,i)), i=0,...,E-1
    g_(v+1)=g_(v,E).

A root removed at step (v,i) has c_i of valuation exactly v, all earlier coefficients of valuation >=v+1, and all later coefficients of valuation >=v. Its unique minimum weight is therefore E v+i. Every remaining root has all coefficients of valuation >=v+1. Induction proves the filtration. As B(z xi) is nonzero, a nonzero remainder coefficient exists for each root and every root eventually exits. Consequently the exact full wild valuation of layer l is

    V_l = sum_(v>=0) sum_(0<=i<E) (E v+i) * (deg g_(v,i)-deg g_(v,i+1)).

This already counts each Frobenius conjugate, so no explicit degree weights or factorization are needed. Since E is even, for parity only odd indices i contribute. Even-degree tame factors may be removed in advance by Section 4's odd filter (with identity retained if singular). Restriction to primitive tame order d is obtained by replacing each degree difference by the difference of gcd degrees with Phi_d mod p, including d=1 for the identity wild fibre. The maximum tame quotient degree is deg g<=m; the wild polynomial quotient degree E can be large, so no polynomial-in-log(n) running-time claim is made. Sparse coefficient evaluation remains valid at each precision, with the same proof as Section 2 in the two-variable quotient.

The normalized wild unit is 1 modulo p: over the unramified tame field the uniformizer xi-1 has norm p; the remaining unit reduces under the totally ramified norm to its E-th power, and the further residue-field norm to F_p makes that power 1 because p-1 divides E. This is #388, including identity and arbitrarily deep wild roots. The tame filtration of Sections 2–3 can therefore run to completion even if a>0, **without** a shallow condition, to determine the normalized rational unit of the whole critical product. Its valuation is V_tame+sum_l V_l, and its unit residue is exactly U from Section 3. Both bits determine the actual discriminant squareclass; the scalar n*p^(-e(n-1)) is a square.

The improved precise prime-selection target is now: for every hard odd square n, some odd p<=n has

    (V_tame + sum_l V_l) mod 2 = 1
    OR U^((p-1)/2) = -1.

This is sufficient, exact for each chosen prime including deep ramification, and uses only actual local harmonic coefficients. It still has no proven universally successful p. The new wild double filtration is a paper derivation from #388's minimum formula with an executable small-control implementation, not Lean verified. The final hosted V8 replay also checks four actual pure-wild norm comparisons at n=225 and 5625, p=3, l=1,2, against independent exact integer multiplication determinants in Z[X]/Phi_(p^l). The wild valuations are respectively (2,6) and (4,12), and all normalized units equal 1. These are identity-fibre controls only, not a test of arbitrary nonsplit wild factors. The implementation is direct Horner for these small controls, with a depth-20 guard, not an efficient large-n implementation. No GRH or global cancellation hypothesis is used, and no extra degree coverage is claimed.

## Lean verification status

`Yamamura.Research.OddOrbitGcdFiltration` now compiles under Lean 4.36 and is kernel-checked: the layer decomposition `Σxs = #(positive) + Σ(pred)` (exact valuation as layer sum), even-orbit parity erasure, and odd-fibre parity preservation. Registered as graph node `odd-orbit-gcd-filtration-input`. Finite étale coefficient division, root-of-unity Newton lifting, and the norm/unit bridge remain unformalized.
