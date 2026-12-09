# Aligned harmonic coefficient limits and reverse ramified squareclass transfer

Refs #1 (target/exploration), scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7544824817, #231/#291/#292/#293/#309. Mathematical research. Reviewed the requested PR descriptions #231/#234/#235/#238/#239/#247/#253–#256/#283/#284/#289–#293/#300/#302/#306/#308 and the full strategy notes of #291/#292/#293/#306; latest #309 formalizes parts of #293 but not the full resultant assembly. Credit #291 for the identity-root harmonic limit and #293 for the all-height formula. The delta here is a coefficientwise limit for ALL prime-to-p critical roots, a finite half-height reconstruction, and an exact reverse transfer / eventual period bound including singular orbits. No universal witness selection is claimed.

## 1. An elementary coefficientwise congruence

Fix an odd square m>1 and a prime p>=5 not dividing m. Set e=floor(log_p m), N_r=m p^r, and work in the finite free Z_p-algebra A=Z_p[X]/(X^m-1). Write u_r for the inverse of p^r modulo m and define

    H_r(X)=p^(e+r) sum_(1<=k<=N_r) X^(u_r k)/k in A.
    B_r(X)=H_r(X)+p^(e+r).

Exponents are interpreted modulo m; the p-adic coefficients are integral because v_p(k)<=e+r. B_r at a root xi is p^(e+r) F_(N_r)(xi^u_r). The alignment is a permutation of prime-to-p roots and of their Frobenius orbits, preserving orbit degrees and the index kappa in #293.

**Lemma.** H_(r+1)-H_r is in p^(e+2r+2) A, for every r>=0.

Proof: the k=pj terms in H_(r+1) are exactly H_r, since p u_(r+1)=u_r mod m. In the remaining terms, a fixed coefficient of X^c is p^(e+r+1) times the reciprocal sum of k in one residue class modulo m, with 1<=k<=m p^(r+1) and p not dividing k. The integers in that residue class run through ALL residue classes modulo p^(r+1) once, since p is prime to m. The sum of inverses of units modulo p^(r+1) vanishes by pairing a and -a (p odd). Hence the coefficient is divisible by p^(e+2r+2). This proof does not need the weighted block estimates or a nonsingularity condition. QED.

Completeness of the finite free algebra gives H=inverse-limit H_r and

    H-H_j in p^(e+2j+2) A,
    H_r-H_j in p^(e+2j+2) A   (r>=j).

No claim that H is invertible or that any particular component of H is nonzero is made.

## 2. Exact local-squareclass reduction, including transitions

For r>=1 use the paper all-depth formula of #293. For an m-th root xi in an unramified splitting field, let O be its Frobenius orbit, f_O its size, v_O=v_p(B_r(xi)), and kappa_O the #293 index (1,2,3 for nonidentity). The identity orbit is denoted 1. Every B_r(xi) is nonzero (F_N has no unit-circle zero, as used in #151/#306). Put

    J_1=min(r,max(0,floor((v_1-e)/2))),
    J_O=min(r,max(0,floor((v_O-e-1)/2))) for O != 1.

For even r>=2 the degree is an odd square, so its discriminant squareclass in Q_p is given by the two coordinates

    V_r = sum_(O!=1) f_O v_O + J_1 + sum_(O!=1) f_O kappa_O J_O mod 2,
    U_r = product_(O!=1) chi_p(N_(F_(p^f_O)/F_p)(overline(B_r(xi)/p^v_O))).

Here V_r is valuation parity, U_r is the quadratic character of the p-free unit, and chi_p is the Legendre symbol. This follows directly from #292/#293: all ramified orbit norms have trivial unit coordinate; the unramified norms have valuation f_O v_O and the displayed residue norm. A local square occurs exactly when V_r=0 and U_r=+1. The rational normalization factors have square exponents. This is a formula for the actual critical resultant/discriminant, not for auxiliary cyclotomic values.

**Finite reconstruction theorem.** At a prescribed even height r=2a>=2, compute

    C=H_a + p^(e+r) in A modulo p^(e+r+2).

If C(xi) is nonzero modulo p^(e+r+2) for every orbit (including 1), its exact valuation and normalized unit residue determine V_r,U_r by the above formula. Indeed B_r-C is divisible by p^(e+2a+2). When a component vanishes modulo the precision, retain that component as unresolved, rather than assign it a squareclass. The computation of H_a uses m p^a terms instead of m p^(2a) terms. It need not compute giant integral norms or factor them. The result covers arbitrary m (including arbitrary prime supports) when the finite test succeeds, but does not assert that one of the ramified primes always witnesses.

## 3. Reverse propagation and eventual period for every fixed ramified tower

For each orbit set w_O=v_p(H(xi)), allowing infinity. There is at most one exceptional height per orbit, namely r=w_O-e when w_O is finite. For any even r>=2 not equal to any such height, let L_r be the orbits with w_O<e+r and C_r those with w_O>e+r (including infinity). The congruence of Section 1 and strict valuation inequalities give:

* On L_r, v_O=w_O and the normalized residue of B_r(xi) equals that of H(xi). Thus J_1=max(0,floor((w_1-e)/2)) and J_O=max(0,floor((w_O-e-1)/2)) for the corresponding low orbits.
* On C_r, v_O=e+r, its normalized residue is 1, and J_1=r/2 or J_O=r/2-1 respectively.

Both follow because the error has valuation >=e+2r+2>e+r. The min with r in the J formula is redundant in either case.

**Reverse-transfer theorem.** Let even 2<=r<t have no boundary w_O=e+j for r<=j<=t, so that C_r=C_t=C. (Equivalently, assume both endpoints nonexceptional and C_r=C_t.) Then

    U_t=U_r,
    V_t-V_r = ((t-r)/2) * ( [1 in C] + sum_(O in C, O!=1) f_O kappa_O ) mod 2.

Proof: each low orbit contributes constants to both coordinates. Each high nonidentity orbit has unit 1 and tame valuation change f_O(t-r), even; its ramified parity changes by f_O kappa_O (t-r)/2. The high identity orbit contributes (t-r)/2 and no tame factor. Sum these changes. In particular, if t-r is divisible by 4, the full actual squareclass agrees at the two degrees, in BOTH directions, including when some unramified leading residues vanish. If the coefficient in parentheses is even the period is already 2 in r. If odd, the valuation parity alternates at successive even heights and the unit sign remains unchanged. QED.

For every fixed m,p, beyond all finite thresholds the set C consists precisely of zero components of H. Therefore the actual local discriminant squareclass is eventually periodic with period dividing 4 in the inflation exponent r restricted to even r (period dividing 2 in a=r/2). If H has no zero component it is eventually constant. This conclusion does NOT require proving that the limits are nonzero. It describes every fixed tower, rather than selecting a positive-density subgrid. The onset is not an effective uniform bound in m,p without additional information about the w_O. Do not infer universal nonsquareness from periodicity. In particular it permits both local coordinates to be trivial at all sufficiently large heights.

## 4. Why this does not close the global theorem

The reverse transfer is only at the same ramified prime, and only when the precise threshold/correction conditions are met. At r=0 the surviving constant term at an unramified base (e=0) can change the norm, so no descent to the actual discriminant at r=0 is asserted. Other primes witnessing a smaller degree need not divide the larger degree. For pure prime-power square degrees m=1, the ramified prime has trivial character and is not a witness (#292). For any prescribed multi-prime square the formulas may be applied separately at each p>=5 dividing its root, but nothing yet forbids all these local squareclasses being trivial simultaneously. Primes outside the degree still need a pointwise selection or a new global obstruction. #255's abstract split-prime cancellation model and #256's genuine local-square examples are not contradicted. #300/#302/#306 provide other character rows only in their stated windows. No claim of new finite degree coverage, GRH resolution, or complete proof.

## 5. Evidence, status and handoff

Hosted V8 exact replay of the committed checker: 603 coefficient comparisons for consecutive heights, 262 half-height coefficient comparisons, 4956 arithmetic cutoff comparisons (including low, high, and identity cases; transitions excluded). The check uses direct modular coefficients of the original normalized harmonic sum, not auxiliary cyclotomic factors; it checks the congruence and cutoff algebra, not a numerical proof of the entire local formula or of periodicity. The p=3 check concerns the elementary congruence only; the all-depth #293 bridge is used for p>=5. No full giant discriminant computed.

Lean candidate RamifiedInflationLimit.lean covers only the natural-number cutoff arithmetic; it is not checked. Local git ls-remote failed (Could not resolve host: github.com); Lean/Lake/Elan absent, fresh checkout, Node CLI, cache, project tests and verifier NOT RUN. Draft per AGENTS.md. No Target/Result/graph/route/verifier changes or formal status promotion.

First formal goal: the residue-class bijection and inverse-pair sum in ZMod (p^(r+1)), then coefficient congruence and completeness, then the actual orbit norm assembly still pending in #309. Commands from fresh branch checkout:

    node Yamamura/Research/check_ramified_inflation_limit.js
    lake exe cache get
    lake env lean Yamamura/Research/RamifiedInflationLimit.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

First remaining mathematical goal: rule out a squareclass-zero outcome for every candidate prime at a prescribed hard-quarter composite square, or construct an unramified witness; periodicity alone cannot provide it.

## Lean inverse-pairing input

`Yamamura.Research.RamifiedInflationLimit` compiled and kernel-replayed clean (cutoff count arithmetic). Additionally `Yamamura.Research.InversePairingInput` kernel-checks the first formal goal inputs: multiplication bijections on residue classes, inversion involution, the inverse fixed-point dichotomy `x⁻¹ = x ↔ x² = 1`, inverse-pair sum symmetry, and the period-four power iteration `x^(4k) = (x⁴)^k`. The group-algebra congruence, harmonic coefficient stabilization proof, and actual resultant assembly remain unformalized.
