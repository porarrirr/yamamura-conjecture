# Orbit-selective ramified parity and a finite-field covering obligation

Refs #1 (scope comment 7549154091), #202/#214/#248/#283/#354/#368/#371/#372. Primary role: mathematical research. All results below are paper arguments; the companion Lean file is only an unchecked elementary parity candidate. No final proof, route or graph change.

Let n=s² be odd, p odd prime, p^e <= n < p^(e+1), a=v_p(n), P=p^a, r=n/P, A=p^e F_n, and L=lcm(1,...,n). The discriminant is n p^(-e(n-1)) times the product of A over nonidentity nth roots, since F'_n=1+...+X^(n-1). The prefactor is a square. A and L F_n differ by a p-adic unit, so their evaluation valuations agree. Critical values are nonzero by the integral formula F_n(z)=1+integral_0^1 (1-u^n) z/(1-uz) du for z^n=1, z!=1; its real part is >= 1-log 2 >0 (the real part of z/(1-uz) is minimized at z=-1).

## 1. Orbit-selective ramified norm lemma

For an irreducible factor of X^r-1 mod p of degree f, choose its Teichmuller root z in the unramified extension K_f. For each j=0,...,a, form the product B_j(z) of A(z xi) over primitive p^j-th roots xi (j=0 means xi=1). Omit the identity for z=1,j=0. This product lies in K_f: the wild cyclotomic extension over K_f is Galois and fixes the product. Thus the orbit's contribution to the valuation of the conductor ord(z)*p^j is f*v_p(B_j(z)), with v_p(B_j(z)) an integer. In particular **every even-degree tame orbit contributes even valuation to every actual conductor, without any depth assumption**, even when individual wild evaluations have fractional valuation.

For a+t <= e+1, t>=1, coefficients with exponent not divisible by P vanish modulo p^t. Consequently A(z xi)=A(z) mod p^t in the integral closure. If v_p(A(z))<t, equality of valuations follows, and v_p(B_j(z))=phi(p^j)*v_p(A(z)). For j>=1 the totient is even, so all wild conductor contributions are even from such orbits. For z=1 the same holds, provided the identity's tame value is shallow; no identity hypothesis is needed if a=0. Therefore it suffices to control **odd-degree** tame orbits, and only the tame conductors can have odd valuation under those controls. This relaxes the all-orbit shallow hypothesis of #372 for valuation parity (not for unit square classes). Credit #368 for the even-degree unramified parity method and #372 for the fibre congruence. For a=0 no fibre precision hypothesis is needed.

## 2. Sparse all-depth formula and a finite-field certificate

For any k>=1, in every integral extension,
A(X) = p^e + sum_{j=0}^{min(e,k-1)} p^j sum_{1<=u<=floor(n/p^(e-j)), p not dividing u} X^(u*p^(e-j))/u (mod p^k).
This follows by partitioning denominator indices by valuation. No split-root assumption or separability assumption on the leading harmonic polynomial. For k=2 and e>=1 write m=floor(n/p^e), b=floor(n/p^(e-1))-pm. With t=z^(p^(e-1)), the residue is
H_m(t^p)+p sum_{1<=u<=pm+b,p not dividing u} t^u/u + p*1_(e=1) (mod p²).
Here H_m(X)=sum_{i=1}^m X^i/i. This recovers the #371 formula in any tame orbit. The variable change permutes the roots within each orbit and preserves orders.

Let G_r=(X^r-1)/(X-1), C=gcd(H_m,G_r) over F_p (squarefree, even if H_m has repeated roots). Lift C to the unique monic factor C2 of G_r over Z/p² by coprime Hensel lifting. Reduce the displayed sparse polynomial in (Z/p²)[X]/C2; the remainder is divisible coefficientwise by p since H_m(X^p)=H_m(X)^p modulo p. Divide coefficients by p and reduce modulo p to obtain W in F_p[X]/C. Put E=gcd(C,W). An irreducible factor of C is deep (valuation >=2) exactly when it divides E. This uses Teichmuller lifting of the factor of G_r, not an arbitrary integer lift of C. If C=1 the test is empty.

**Sufficient certificate for arbitrary bands:** if a=0 or a<=e-1, deg C is odd, every irreducible factor of E has even degree, and (when a>0) A(1) is nonzero modulo p², then the discriminant valuation is odd. Indeed odd-degree factors of C have valuation exactly one; non-singular odd factors have valuation zero. Even-degree factors may be arbitrarily deep by Section 1. When a>0 apply that section with t=2. For each tame conductor D>1, replace C by gcd(H_m,Phi_D mod p) and obtain the corresponding parity; every conductor divisible by p has even valuation. Hence a unique odd-degree singular factor gives a single-coordinate witness even for ramified n, if the other odd factors are absent and the identity is shallow.

The unresolved sufficient covering theorem is: for each hard odd square outside known certificates, either a nonsingular #202 negative-character witness exists or an odd prime p<=n meets the explicit C,E,identity test above. The test uses only two p-adic layers, gcds of degree <=m, and arithmetic in finite quotient rings; it does not assume non-squareness or a global cancellation conclusion. This covering assertion is unproved, and is not known to be necessary. For a>=e and a>0 the singular certificate is not applicable. Even without a deep odd factor, deg C can be even; unit-sign witnesses and higher depth odd orbits may be needed. GRH alone is not a proof of this moving-band coverage; no GRH used in the lemmas.

## 3. Ramified extension of #371's bands 6 and 8

Use the exact irreducible degree-5 and degree-7 tables from #371 at p=11 (order 80525 and 9743585, respectively, with all second-layer residues nonzero for e>=2). H_m(1) is nonzero in these bands. For a<=e-1, including a>0, the same order test T|r iff T|s² applies because T is coprime to 11. The odd-degree orbit occurs precisely if D|s, with D=16105 or 9743585. Section 1 gives
v_11(disc(F_n))=a-e(n-1)+11^a*(m-1)*1_(D|s).
Here a is even, so D|s gives a witness. More precisely the tame coordinate T has odd valuation and every other actual coordinate has even valuation. This is an application of the #372 congruence to the #371 tables, not a new universal coverage claim.

Hard ramified controls found by exact integer interval arithmetic: (m,e,s,k,b)=(6,13,14703865,47,2) and (8,19,22186143045,68,0); both have v_11(s)=1. Their local coefficient rows were independently recomputed in the monic quotient modulo 121 by Teichmuller powering x^(11^f), using all 11 next digits for e>=2. Reproduction: use #371's exact checker and verify the displayed interval, order divisibility and a<=e-1. No full enormous polynomial determinant computed. The additional attempt to search for a strict deep-even/shallow-odd hard ramified example for primes below 80 timed out after 200 seconds; no such example is asserted. No novelty claim relative to uninspected future PRs.

## Verification and handoff

Lean 4.36.0 now compiles `Yamamura.Research.OrbitSelectiveRamifiedParity` with no `sorry`: kernel-checked weighted orbit parity, even wild-fibre cancellation, exact sixth/eighth hard-band certificates, and replay dimensions. Orbit products in unramified fixed fields, two-layer Hensel gcd strata, p² identity congruences, actual conductor norm valuations, per-tame-conductor parity formulas, modular digit-row replay integration, and adaptive coverage remain unformalized. Local verification: PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. First formal goal: verify the elementary weighted parity statement, then formalize orbit product in the unramified fixed field and Hensel coefficient division. First mathematical goal: the explicit pointwise covering assertion in Section 2, or a counterexample to that restricted certificate family.

Commands: lake exe cache get; lake env lean Yamamura/Research/OrbitSelectiveRamifiedParity.lean; python3 -m unittest discover -s tests; python3 scripts/verify.py.

## Lean verification status

`Yamamura.Research.OrbitSelectiveRamifiedParity` now compiles under Lean 4.36 and is kernel-checked: even residue degree makes depth parity irrelevant `(f·a)%2=(f·b)%2`, and even fibre multiplicity forces even weighted valuation. Registered as graph node `orbit-selective-parity-input`. Orbit norm, the two-layer Hensel gcd bridge, the per-tame-conductor parity formula, and wild conductor parity remain unformalized.
