# Growing-precision factorwise congruence obstruction for actual harmonic norms

Refs #1 (target/exploration), scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7545638740, #294/#296/#297/#323/#325/#328 and concurrent #331/#332/#334–#339. Primary role: mathematical research. Draft, not kernel checked. **Credit #334 for the growing mod-p pool, including its uniform AP interval input; credit #332 for the fixed-precision prime-square reciprocal/Gauss-norm construction.** The new delta is simultaneous growing precision at the same growing prime scale, an explicit modulus using only the leading mod-p harmonic root degrees, and the Mobius-pattern formula for ALL conductors of a prescribed factorization pattern. This is an obstruction to restricted local tests, not a proof or refutation of the fixed conjecture.

## 1. Exact statement

Fix positive integers a_1,...,a_r and an integer J>=2. There is c>0 such that for every sufficiently large integer k one can choose distinct primes q_i>3 with n=(prod q_i^a_i)^2 strictly in the third dyadic quarter. Put H=floor(c k^(1/3)), A=H^2, and L=lcm(1,...,n). For every conductor d>1 dividing n write R_d=Res(Phi_d,L F_n), with the fixed F_n=1+sum X^j/j.

For every prime p<=H, **including 2**, there exists a unit C_p in 1+p Z_p, independent of d, such that

    R_d = C_p^mu(d) mod p^A.

In particular every nonsquarefree conductor has R_d=1 mod p^A, and every squarefree conductor has one of two reciprocal residues. Here mu is the ordinary Mobius function. At odd p all factors are local unit squares; at p=2 the hard-quarter identity gives all factors 1 mod 8 (C_2=1 mod 8). For every odd H<p<=H^3 with leading band <=J, every factor is 1 mod p. No RH/GRH is used.

For prime roots this states S=R_(q^2)=1 mod T_k, where T_k=prod_{p<=H} p^(H^2); R_q has the lower constant residue at each such p and is locally square, individually. Since log T_k=H^2 theta(H) and theta(H)~H, T_k>=n^eta for some fixed eta>0 for all sufficiently large k. The congruence does not say S is a rational square. This strengthens #332's fixed T and #334's mod-p growing pool without reducing the prime scale. In particular precision and pool size cannot be treated as independent fixed-parameter escape results.

## 2. Uniform finite-ring harmonic lemma

Fix a prime p, integer A>=1 and E_p=lcm{p^j-1:1<=j<=p-2}, with the empty lcm 1. Suppose n is odd, all its prime divisors q satisfy q=1 mod p^(3A) E_p and q>A p^A. Suppose e=floor(log_p n)>=A.

Set t=p^(e-A+1), m=floor(n/t)<p^A, and
    B(Y)=sum_{j=1}^m (p^(A-1)/j)Y^j.
All coefficients are p-integral, one is a unit (j=p^(A-1)), and p^e F_n(X)=B(X^t) mod p^A by inspecting valuations of denominators. Since p does not divide n, raising primitive dth roots to t permutes them. With u=L/p^e, this proves
    R_d = u^phi(d) Res(Phi_d,B) mod p^A.

Work in a finite Galois splitting extension of Q_p for B, using v(p)=1. Write B=b prod_alpha (Y-alpha), with multiplicities. Replace each nonintegral alpha by gamma=alpha^(-1), and keep every integral root as gamma=alpha. Reciprocity of Phi_d (d odd >1, even degree) gives
    Res(Phi_d,B)=c_0^phi(d) prod_gamma Phi_d(gamma),
where c_0=b prod_{v(alpha)<0} alpha. The Gauss norm product formula says |c_0|_p=1 because B has integral coefficients and at least one unit coefficient. The set of nonintegral roots is Galois invariant, so c_0 belongs to Q_p, hence is a Z_p unit. The same is true of u. Since p^(A-1)(p-1) divides phi(d) (for p=2 use 2^(A-1)), both unit powers are 1 mod p^A.

**Uniform unit-root exponent, the key new estimate.** Write M=floor(n/p^e)<p. Mod p, B(Y) is (sum_{i=1}^M Y^i/i)^(p^(A-1)). The residue of a unit gamma is therefore a root of the degree M-1 nonzero-root harmonic factor, of residue degree <=p-2. Its multiplicative order divides E_p, even though the original root may lie in a much more highly ramified extension. Every gamma individually generates an extension of degree at most deg B<p^A, including inverses. A positive valuation in that field is at least p^(-A). Thus v(gamma^E_p-1)>=p^(-A) unless the difference is zero. For any z with v(z-1)>0, the binomial theorem gives v(z^p-1)>=min(1+v(z-1),p v(z-1)). After A successive p-powers the valuation is >=1 (induct with lower bounds p^(j-A)), and after another A it is >=A. Consequently
    gamma^(E_p p^(2A))=1 mod p^A.
This bound uses the residue order of the MOD-p harmonic polynomial, not the exponent of the full splitting-field unit group. The latter would make a growing-precision modulus prohibitively large.

For a unit gamma and d=q^b d', q not dividing d', consider two cases. If d'=1, Phi_(q^b)(gamma)=sum_{i=0}^{q-1}(gamma^(q^(b-1)))^i. The base has period dividing E'=E_p p^(2A) modulo p^A. The first q-1 terms are a multiple of p^A complete periods because p^A E' divides q-1; the last term is 1. If d'>1, use
    Phi_d(X) Phi_(d')(X^(q^(b-1))) = Phi_(d')(X^(q^b)).
The residue of gamma has order dividing E_p; every prime dividing d' is coprime to E_p because it is 1 mod E_p. Thus Phi_(d')(gamma) is a unit: its roots in characteristic p have exact order d'. Both substituted arguments are gamma mod p^A, so the quotient is 1 mod p^A. This proves Phi_d(gamma)=1 for every unit gamma at every precision in the stated range. No division by a nonunit is made.

For nonunit gamma (zero included), v(gamma)>=p^(-A) unless gamma=0. Every divisor h>1 of d is >=min q>A p^A, so gamma^h=0 mod p^A. Apply the cyclotomic Mobius product, whose denominators are units at nonunit gamma:
    Phi_d(gamma)=prod_{h|d}(1-gamma^h)^mu(d/h)
                 =(1-gamma)^mu(d) mod p^A.
Define C_p=prod_{gamma nonunit}(1-gamma). This product is Galois invariant and congruent to 1 modulo the maximal ideal, so C_p belongs to 1+p Z_p. Combining all roots with the scaling factors proves the formula, with multiplicities and nonmonic B allowed. Congruences descend from the splitting extension by v(p)=1.

At p=2, the same lemma applies (there are no unit gamma when the mod-2 harmonic factor is constant). For hard-quarter n, all d coprime to 6 give R_d=1 mod 8, as in #96/#172/#334. Independently: write Q=2^k, y=X^(Q/4); Q F_n modulo 8 equals y^4[1+2(y^(-2)+3y^2)+4(y^(-3)+y^(-1)+y)]. Multiplication by the two parenthesized Laurent polynomials defines matrices U,V over Z in the cyclotomic algebra. Their traces are 4mu(d), 3mu(d), while Tr(U^2)=10mu(d)+6phi(d), by Ramanujan sums since d is coprime to 6. Hence e_2(U)=8mu(d)^2-5mu(d)-3phi(d). The determinant 1+2Tr U+4Tr V+4e_2(U) is 1 mod 8; the y^4 norm and odd denominator-clearing unit contribute 1. In particular choosing a squarefree d in the lemma shows C_2=1 mod 8 when A>=3.

## 3. Growing precision and prime patterns in every sufficiently large quarter

For H>=3 put A=H^2, B=H^3 and use the modulus
    D=lcm(1,...,B,
          {p^(3A) E_p : p prime, p<=H},
          {p^j-1 : H<p<=B prime, 1<=j<=min(p-2,J-1)}).
The elementary bounds psi(x)=O(x), theta(x)=O(x) yield
    log D <= psi(B)+3A theta(H)
             + sum_{p<=H} (sum_{j=1}^{p-2} j)log p
             + J(J-1)theta(B)/2
           = O_J(H^3).
(The empty sum for p=2 is zero.) Therefore even A=H^2 costs only the same order in log D as the original mod-p pool.

Use the unconditional uniform AP interval theorem of Thorner–Zaman, *Refinements to the prime number theorem for arithmetic progressions*, Math. Z. 306 (2024), arXiv:2108.10878v2, Theorem 1.1 and (1.7)-(1.8), https://arxiv.org/abs/2108.10878. For any fixed delta>0, there is an absolute-for-delta exponent K such that for all sufficiently large x>=D^K, each reduced class mod D contains a prime in (x-delta*x,x]. Indeed use epsilon=1/100, delta_1=delta_2=1/100 in (1.8) (even with the exceptional zero, 32/37+epsilon<1). A fixed-ratio interval eventually has h>=x^(1-delta_1); x>=D^K with K>=100 gives D<=x^delta_2. The theorem's relative error is bounded by a constant times exp(-c log x/(log D+O_delta(1)+(log x)^(2/5)(loglog x)^(1/5))). Choose K sufficiently large and then x sufficiently large so the error is <1/2. Its main term is positive by (1.7), including an exceptional zero. No assumption about zeros beyond the published unconditional theorem. Constants are not numerically audited here.

Write W=sum a_i and X=((25/16)2^k)^(1/(2W)). Choose fixed delta>0 with (25/16)(1+delta)^(2W)<7/4. Partition [X,(1+delta)X] into r disjoint fixed-ratio subintervals and use the above theorem (with a common K for these finitely many ratios) in each, in the class 1 mod D. For H=floor(c k^(1/3)) with sufficiently small c depending on the fixed pattern and J, log D=O_J(c^3 k) implies X>=D^K. We obtain distinct q_i in these intervals, giving n in the strict hard quarter. All q_i>B and q_i>A H^A for sufficiently large k because log(A H^A)=O(H^2 log H)=o(k), while log q_i is of order k. Also floor(log_p n)>=A for p<=H by the same inequality. The lemma in section 2 applies to every small prime.

For H<p<=B with leading digit M<=J, the mod-p harmonic factor has root orders dividing lcm_{j<=min(p-2,J-1)}(p^j-1), included in D; q_i=1 mod p and mod p-1 as well. The same root argument at precision 1 (no high p-power modulus needed), or #323/#334's established leading-band identity, gives Phi_d(root)=1 and R_d=1 mod p. For p<=H, T_k=prod p^A has log T_k=A theta(H)~H^3, while log n~k log 2. Thus a fixed eta>0 gives T_k>=n^eta eventually.

## 4. Evidence and scope

The accompanying exact Python checker uses monic truncated harmonic cases, modular multiplication determinants and binary geometric sums; it verifies 36 prime-power conductor norm residues (including 12 actual prime-square pairs, several R=10 mod 27 rather than 1, and auxiliary q^3 conductor evaluations), and 4 mixed conductor residues at an actual hard-quarter two-prime square. All listed prime roots are certified by trial division; SymPy is used as a search prefilter only. It checks residues after scaling by units whose phi(d)th powers are 1 mod p^A. It does not test the general nonmonic root proof or numerically verify the uniform AP theorem; those are prose arguments. Local execution passed. An independent preliminary mod-p checker passed 9 actual leading cells, 22 all-digit geometric cells, 32 mod-8 norm controls, 6 dyadic coefficient controls and 2 exact integer norms; its initial larger SymPy run timed out and was reduced. Credit #334 for that overlapping result; the main checker concerns the new precision formula.

Lean 4.36.0 now contains `Yamamura.Research.GrowingPrecisionNormEscape`: kernel-reduced exact period congruences, truncation rows, representative hard-quarter inequalities, mixed-degree square and hard-quarter arithmetic, the nontrivial precision residue comparison, and Mobius-pattern pair counts. The elementary valuation iteration, unit-root residue-degree bound, reciprocal/Mobius norm formula, modular resultant construction, and external unconditional AP theorem remain unformalized. Local verification: PASS exact Python modular-resultant checker (36 prime-power norm residues; 4 mixed norm residues); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). No changes to Target, Result, proof graph, STATUS, selected route, verifier or toolchain. First remaining formal goal: prove the elementary valuation iteration with positive valuation >=p^(-A), then the unit-root residue-degree bound and reciprocal/Mobius norm formula; finally integrate the external unconditional AP theorem. Keep candidate status.

Remaining mathematical obligations: D=1 globally is not excluded, and neither is shallow/large common support for D>1. This does not prove a universal local witness, does not imply that no such witness exists, and does not remove the GRH triangle-inequality barrier. It eliminates reliance on arbitrary fixed precision and the simultaneous growing pool/depth above as universal certificates, even for actual prime-square factors. A successful proof needs information beyond this range (or a different global argument).

## Lean growing precision input

`Yamamura.Research.GrowingPrecisionInput` kernel-checks the congruence inputs: the dyadic calculation (every odd square is `1 mod 8`), even-exponent squareness `C^(2m) = (C^m)²`, Möbius exponent additivity `C^(a+b) = C^a·C^b`, principal-unit powering, and congruence powering in `ZMod m`. Registered as graph node `growing-precision-input`. The simultaneous growing-precision congruence `R_d = C_p^μ(d) mod p^A` assembly, root-field exponent bounds, and the Thorner–Zaman analytic interface remain unformalized.
