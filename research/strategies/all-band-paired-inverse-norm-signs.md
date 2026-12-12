# All-band paired inverse-Frobenius actual prime-square norm signs

Refs #1 (target/exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7549371431), #253/#301/#305/#308/#312/#340/#341/#345/#346/#348/#352/#365/#366/#369/#370/#376/#381/#382/#383. Primary role: mathematical research. Main base 00c744462ecc6345bdaab4d24841d3acf07b9029. Latest PR metadata checked through #386. Candidate prose theorem, not a universal proof.

## 1. Exact paired residues (all leading bands)

Let q,p be distinct odd primes, n=q², L=lcm(1,...,n), A=L F_n for the fixed F_n=1+sum X^i/i, U=Res(Phi_q,A), V=Res(Phi_(q²),A). Write E=floor(log_p n), m=floor(n/p^E), 1<=m<p, and alpha=L/p^E mod p, a nonzero scalar. In F_p[X],
 A(X)=alpha H_m(X)^(p^E), H_m(X)=X g_m(X), g_m= sum_(i=1)^m X^(i-1)/i.
For E=0 the constant L term would remain; therefore assume p<=n (E>=1). Indeed only denominators with maximal p-adic exponent E survive, and Frobenius fixes the coefficients.

Let R be the multiset of the m-1 roots of g_m in an algebraic closure, with multiplicities. All are nonzero. Let h be the multiplicity of 1 and M the lcm of the orders of all nonidentity roots (empty lcm 1). Assume q congruent to epsilon*p^j mod M, epsilon in {+1,-1}, j>=0. More generally it suffices that powering by q sends the nonidentity root multiset to itself (epsilon=+1), or to its inverse multiset (epsilon=-1). In either case powering by q² permutes the multiset. No simplicity, full splitting, or irreducibility hypothesis.

Define S=1 for epsilon=+1 and S=(-1)^h/m in F_p for epsilon=-1. Then the exact residues are
 U=(alpha/m)^(q-1) q^h S,
 V=(alpha/m)^(q(q-1)) q^h/S.
Both nonzero. Proof: for d=q or q², monicity of Phi_d, even phi(d), product of primitive roots 1, and leading coefficient 1/m of g_m give
 Res(Phi_d,H_m)=m^(-phi(d)) product_(r in R) Phi_d(r).
The reduction of A and Frobenius on F_p give R_d=alpha^phi(d) Res(Phi_d,H_m). At r=1, both Phi_q(1) and Phi_(q²)(1) equal q. For other r the ratios are (r^q-1)/(r-1) and (r^(q²)-1)/(r^q-1), since the multiset hypothesis ensures r^q!=1. Their product over nonidentity roots is respectively S and 1/S: the latter follows from q² permuting those roots. In the inverse case the first ratio product is
 product_(r!=1) (r^(-1)-1)/(r-1) = (-1)^(m-1-h)/(product_(r!=1) r)=(-1)^h/m,
by Vieta. For m=1 all products are empty and the formula holds. This uses actual U,V, not auxiliary norms.

Writing chi for the Legendre character mod p, the two signs are equal and explicitly
 chi(U)=chi(V)=chi(q)^h for the plus branch;
 chi(U)=chi(V)=chi(m) chi(-q)^h for the inverse branch.
Thus UV is a p-adic unit square on these rows, but if the displayed sign is negative NEITHER actual factor is a rational square. This excludes D=1 there even though the total local square test gives no witness.

## 2. Infinite hard prime-square families and collision implication

Fix any odd p and 2<=m<p with chi(m)=-1. Choose q in the fixed reduced prime progression q=-1 mod lcm(2,p,M). This ensures the inverse branch and chi(-q)=+1. Every such q with leading p-band m has both actual signs negative. Infinitely many such prime q have n=q² in the strict third dyadic quarter: since log_2(p) is irrational, infinitely many E have (m+1/2)*p^E / 2^k in a fixed closed subinterval of (3/2,7/4) for some k. A fixed sufficiently small delta>0 then gives the whole interval [(m+1/2-delta)p^E,(m+1/2+delta)p^E] in that quarter and band. Taking square roots gives intervals of fixed relative positive length with endpoints tending to infinity. The ordinary unconditional prime number theorem in the fixed arithmetic progression supplies primes there for every sufficiently large selected E. No density-one or all-q claim.

If UV is a rational square, U=D x², V=D y² for the common positive squarefree D. The negative joint sign implies chi(D)=-1. Hence at least one prime ell|D has chi(ell)=-1. By #253/#305's actual upper lift filter and norm residue degree, f=ord_q(ell)=ord_(q²)(ell) is odd. It follows from #381/#383's exact parity matching formula that chi(J2)=-1 for their parity index J2 (sf(J2)=D under squareness), and ell^f² divides J2. From #366, ell^f divides the matching lcm; from #365/#369/#370 the corresponding weighted synchronized/direct/relative common-zero indices must have their sound common-odd support at ell; if f>1 it is also in the #340 nonsplit support G_q. If f=1 then ell=1 mod q² and ell>=2q²+1. Thus a collision support intersection containing only quadratic residues modulo p is incompatible with squareness on this family, without RH/GRH. In particular this is an actual negative-character cut, not merely an assertion that D divides some index. The parity index and ideal bounds are credited to those PRs; their full ideal bridges are not reverified here. No uniform upper bound or guaranteed absence of negative eligible primes is proved.

## 3. Evidence and novelty limits

Local Python/SymPy exact replay passed 702 modular formula cells (including nonsplit factors, repeated roots and identity roots) and 40 independent direct cyclotomic polynomial modular resultant comparisons. Actual hard controls (p,m,q; normalized residues): (3,2,5;2,2), (5,3,239;2,3), (7,3,29231;5,3), (13,5,41212079;8,5), (17,3,646271;6,3). The residues strip only a nonzero square scalar, preserving signs. These are D=1 exclusions, NOT complete nonsquareness certificates or new solved degrees. Credit #381/#312 for the p=3 Band-2 case, #301/#308 for factorwise leading-band signs, #179 for signed Frobenius actions, #323 for multiset transfer. Distinct candidate delta: paired exact prime-square norm residues in arbitrary bands, including identity factors, with an unconditional family-level negative-character cut on the exact odd collision support. No priority claim on overlapping resultant identities.

## 4. Verification and handoff

Lean 4.36.0 now compiles `Yamamura.Research.PairedBandInverse`: kernel-checked inverse-root ratio, paired residue square-product identity, exact first hard-control dimensions, and replay dimensions. Finite-field root multisets, harmonic resultant identities, common-sign extraction, negative-character collision cuts, parity matching indices, and prime-distribution applications remain unformalized. Local verification: PASS exact Python/SymPy checker (702 formula cells, 40 direct cyclotomic comparisons, five actual hard prime controls); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. No Target/Result/graph/STATUS/route/workflow/verifier changes. Graph remains exploration. Full patches of all cited PRs not audited; #340/#366/#370/#373 notes read, other cited PR metadata reviewed. First formal goal: compile field identities, then prove the root-multiset resultant identity including multiplicity at 1. First mathematical gap: force either a negative eligible support contradiction or a different local witness for every hard q; the all-positive D=1 blind zone remains outside these families (#331/#332/#334). No complete proof.

Replay:
    python3 Yamamura/Research/check_paired_band_inverse.py
    lake exe cache get
    lake env lean Yamamura/Research/PairedBandInverse.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## Lean verification status

`Yamamura.Research.PairedBandInverse` now compiles under Lean 4.36 and is kernel-checked: inverse-root ratio `(r⁻¹−1)/(r−1)=−r⁻¹` and the paired residue product cancellation `(a²ts)(b²t/s)=(abt)²`. Registered as graph node `paired-band-inverse-input`. The root-multiset resultant identity including root 1, exact norm residue formulas, and negative-character collision cuts remain unformalized.
