# Wild cyclotomic norms have trivial normalized unit character

Refs #1 (target/exploration, scope comment 7549276190), #202/#214/#248/#283/#354/#368/#371/#372/#374/#375. Primary role: mathematical research. Paper proof; Lean candidate only for elementary residue arithmetic. No claim that the example was previously unresolved by all other primes.

## 1. All-depth local norm theorem

Let p be an odd prime, n=s² odd, a=v_p(n), r=n/p^a, and p^e<=n<p^(e+1). Write A=p^e F_n in Z_p[X]. Its actual critical values at nonidentity n-th roots are nonzero (see #374). The critical-product/discriminant factor n p^(-e(n-1)) is a rational square, since n is an odd square and n=1 mod 4. Write the normalized unit character of x in Q_p^* as chi_p(x/p^v_p(x)).

For each irreducible factor h of X^r-1 over F_p, choose a Teichmuller root z in the unramified extension K/Q_p of degree f=deg h. For j>=1 set E=phi(p^j), L=K(xi), with xi primitive of order p^j. The extension L/K is totally ramified of degree E: Phi_(p^j)(1+T) is Eisenstein over K. Its uniformizer pi=xi-1 has N_(L/K)(pi)=p, because the shifted cyclotomic polynomial has constant term p and E is even. The actual orbit contribution is N_(K/Q_p) N_(L/K)(A(z xi)). This statement includes z=1, and there are no omitted wild roots. For j=0 only z=1 is omitted.

For any nonzero x in L, write x=pi^w u with u a unit of L and w integral (possibly negative for a general x). Since all L/K automorphisms act trivially on the residue field F_(p^f), the unit N_(L/K)(u) reduces to bar(u)^E. The outer unramified norm reduces to the finite-field norm; thus

    v_p(N_(L/Q_p)(x)) = f w,
    p^(-fw) N_(L/Q_p)(x) = 1 mod p,

because N_(F_(p^f)/F_p)(bar(u)) belongs to F_p^* and p-1 divides E. Therefore the full wild orbit has local square class [p]^(f w mod 2). In particular every wild conductor's rational norm has normalized unit character +1, even with arbitrarily deep singularities, even when a=e, and including odd-degree tame orbits. This strengthens the shallow square-class transfer in #372 in a different direction; it does not assert the wild valuations themselves are even. No global cancellation or GRH used.

## 2. Exact all-depth valuation formula using an Eisenstein remainder

Reduce A(z(1+T)) modulo the monic Phi_(p^j)(1+T) in O_K[T], obtaining sum_(i=0)^(E-1) c_i T^i. Discard zero coefficients. The E-adic weights E v_p(c_i)+i are pairwise distinct modulo E, so the minimum w is unique. Since v_pi(p)=E, v_pi(A(z xi))=w exactly. The contribution of this orbit to the actual conductor ord(z)*p^j is f w. Its normalized rational unit is 1 modulo p by Section 1. This works for arbitrary high leading bands, without requiring a<=e-1 or avoiding deep odd-degree factors.

For tame orbits j=0, z !=1, let t_h=v_p(A(z)), u_h=overline(A(z)/p^t_h). Their contribution has valuation f t_h and normalized unit N_(F_(p^f)/F_p)(u_h). Thus the discriminant's two local square-class bits are exactly

    V = sum_(h != X-1) f t_h + sum_(h,j>=1) f min_i(E_j v_p(c_(h,j,i))+i) mod 2,
    C = product_(h != X-1) chi_p(N_(F_(p^f)/F_p)(u_h)).

The square prefactor has no effect on either bit. Grouping by ord(z)*p^j gives each actual conductor valuation parity, and a single-coordinate certificate follows whenever exactly one such parity is odd. Even-degree orbits can be dropped for V but not generally for C.

All coefficients are computed by reduction of the actual A, not by replacing F_n with F_r. The sparse coefficient partition of #374 applies at every precision. For wild w, precision p^k suffices once some known weight is strictly less than E_j k, since every unknown coefficient contributes weight at least E_j k. For tame t_h, stop when a nonzero residue appears. Nonvanishing guarantees termination for fixed n,p; no uniform efficient bound claimed.

## 3. New one-layer ramified unit certificate

Put H_m(X)=sum_(i=1)^m X^i/i in F_p[X] for m=floor(n/p^e). Set G_r=(X^r-1)/(X-1). If

    C0=Res(H_m,G_r) in F_p^*, chi_p(C0)=-1,

then disc(F_n) is not a square in Q_p, for any a, irrespective of A(1) and of every wild valuation. Proof: A mod p = H_m^(p^e), so the tame critical product is a unit and its residue is C0^(p^e)=C0 (resultant signs agree since deg G_r=r-1 is even). Every wild orbit has normalized unit 1 by Section 1. A nontrivial unit character excludes a square whether the total valuation is even or odd. The small determinant in #202 is applicable with G_r and no factor n mod p, rather than the full discriminant reduction that vanishes when p|n.

## 4. Strict hard ramified control (beyond the shallow-fibre hypothesis)

p=7129 is prime, s=3p=21387, n=457403769, and 402653184<=n<469762048 (k=28). Here a=e=2, r=m=9, p=1 mod 9, H_9(1)=0 mod p. Hence neither the t=2 shallow-fibre hypothesis of #374 nor the all-shallow hypothesis of #372 applies. The tame roots split: z=1726 has order 9. H_9(z^j), j=1,...,8, modulo p, are

    7077, 889, 2463, 7122, 2154, 5856, 5436, 4649.

Their product is 2860 mod 7129 and 2860^3564=7128 mod 7129. Equivalently the separate Phi_3 and Phi_9 resultants are 1361 and 924. The tame product is nonsingular and has negative quadratic character. Every wild orbit has positive normalized unit character regardless of depth. This proves the actual rational discriminant is not a square in Q_7129. It is unnecessary to compute any huge wild determinant or claim a particular valuation. This example is strict relative to the hypotheses at the same prime, not a claim of first overall degree coverage.

## 5. Remaining moving-prime obligation

A concrete sufficient universal covering assertion is: for every hard odd square not already proved, some odd p<=n has either (i) the one-layer tame resultant of Section 3 nonsquare, (ii) a negative normalized tame character from deeper lifts as in Section 2, or (iii) an odd exact weighted Eisenstein/tame valuation sum as in Section 2. This is a finite-field and local coefficient selection problem, without any auxiliary global squarefree-kernel assumption. The test is exact for each chosen p; it is not known whether restricting p<=n covers all degrees. For p>n the same local method applies with e=0 and a=0, but loses the leading-band compression. The special case of prime squares at their ramified prime has r=1 and the unit test is empty, so the new criterion alone cannot cover all prime squares. Fixed finite prime sets and singular-only routes already have obstructions in #248. The existence assertion above remains unproved, both unconditionally and under GRH. No GRH used in Sections 1–4.

## Replay and handoff

Exact Python arithmetic (standard library, no floating point) checks the hard quarter, primality, residue order, all eight evaluations, complementary factor products and Euler criterion. Independently checked using SymPy's integer resultant on H_9 and G_9/Phi_3/Phi_9. Lean 4.36.0 now compiles `Yamamura.Research.WildCyclotomicUnitNorm`: kernel-checked finite-field norm exponent arithmetic, exact hard ramified-degree and Euler-residue certificates, and replay dimensions. Shifted cyclotomic uniformizer norms, reduction of unit norms, Eisenstein exponent uniqueness, tame-orbit character separation, discriminant dependence, and the actual local-field norm bridge remain unformalized. Local verification: PASS exact checker (hard control n²=457403769,p=7129, eight unit evaluations, tame product 2860, Euler residue -1) plus independent SymPy resultants; PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. First remaining unresolved goal: formalize norm of the shifted cyclotomic uniformizer, norm reduction, and Section 3 actual discriminant link.

    python3 Yamamura/Research/check_wild_unit_norm.py
    lake exe cache get
    lake env lean Yamamura/Research/WildCyclotomicUnitNorm.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

No Target/Result/route/graph/STATUS/workflow changes.

## Lean verification status

`Yamamura.Research.WildCyclotomicUnitNorm` now compiles under Lean 4.36 and is kernel-checked: the wild-unit exponent core `u^d=1, d∣e → u^e=1`, and the exact hard control certificate — tame resultant digits product `2860` in `ZMod 7129` with Euler residue `-1` (`hard_residue_arithmetic`). Registered as graph node `wild-unit-norm-input`. Shifted cyclotomic uniformizer norm, unit norm reduction, and the actual discriminant bridge remain unformalized.
