# Reciprocity-projected squareclass cuts and forced cross-band collisions

Refs #1 (target, exploration; scope comment https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7542457891), #96/#151/#202/#231/#235/#239/#255/#256, latest reviewed through #259. Primary role: mathematical research. Evidence: prose proof candidate with exact standalone integer checks, not a complete proof. The new step is to project the collision problem by a character at a prime dividing the degree, rather than requiring private support against *all* complementary conductors as in #235/#239. The norm residue-degree input is standard and overlaps #231. No priority claim for that input.

## Concurrent work and narrowed delta

After opening this draft, PRs #260–#263 were reviewed. #260 independently proves the same degree-prime character projection (indeed its unsaturated gcd cut is stronger than (2)) and the same n=3249 certificate, including an above-degree conclusion. Credit #260 for these overlapping results; sections 1–2 are an independent derivation, not a new claim relative to #260. The distinct delta of this draft is section 3: the exact 1800-band exclusion and the infinite progression forcing collisions above that cutoff, including the q=599 above-degree constraint; and section 4's explicit modified abstract model. #262's cross-index constraints and #263's sieve are complementary, not used here.

## 1. Global square hypothesis: projected parity cut

Let n>1 be an odd square, L=lcm(1,...,n), A=L F_n and R_d=Res(Phi_d,A)>0 for 1<d|n. By #151 and the cyclotomic factorization, the discriminant has the rational squareclass of P=prod R_d. All R_d are odd (#96/#255). For an odd prime q|n let D_q={d>1:d|n, q does not divide d}. Define chi_q(t)=(t/q) on q-adic units.

**Lemma.** For every prime p!=q with (p/q)=-1, and every d|n with q|d, v_p(R_d) is even. This includes p dividing d: write d=p^a d_0, with p not dividing d_0. The residue degree of every prime above p in Q(zeta_d) is ord_{d_0}(p); the p-power cyclotomic part is totally ramified and the prime-to-p part unramified locally. Since q divides d_0, ord_q(p) divides that residue degree. A nonresidue modulo q has even order, so the degree is even. The integral norm valuation formula v_p(N alpha)=sum_{mathfrak p|p} f_mathfrak p v_mathfrak p(alpha) gives the result without any simplicity, band, or valuation-depth assumption. The norm is that of the actual algebraic integer A(zeta_d), not an auxiliary seed.

Assume disc(F_n) is a rational square. Then for every p!=q with (p/q)=-1,

    sum_{d in D_q} v_p(R_d) = 0 mod 2.                         (1)

For any subset E of D_q write V=prod_{d in E} R_d and W=prod_{d in D_q minus E} R_d. Let V0 be V with its entire q-power removed. Obtain U by repeatedly dividing V0 by gcd(V0,W) until the gcd is 1 (W fixed); this removes precisely the primes supported by W. If chi_q(U)=-1, some prime p!=q dividing U has (p/q)=-1 and odd valuation in U. Its valuation in V is unchanged, its valuation in W is zero, and all q-containing conductors have even p-valuation by the lemma. Thus v_p(P) is odd, contradicting the square assumption. In particular:

    disc square implies chi_q(U)=+1 for EVERY such E.           (2)

This is an exact factorization-free certificate of an actual odd-valuation prime, with no p cutoff. Compared with #235/#239, isolation is required only from the q-free complement, even if the prime is shared with any number of q-containing factors. More generally several q can be used at once: a p with negative character at every q in a set T can have odd incidences only at conductors coprime to prod_{q in T} q. Equivalently the valuation parity matrix has prescribed zero entries according to the Legendre-symbol vector of its rows; (1) is a genuine restriction on the global cancellation problem. Summing the row constraints implies the usual product-of-unit-characters constraint, but does not conversely identify which primes must collide.

## 2. Two remaining conductors when n=9q^2

Let q>3 be prime, n=9q^2. Then D_q={3,9}. Under the square hypothesis, for every p!=q with (p/q)=-1,

    v_p(R_3) = v_p(R_9) mod 2.                                 (3)

Hence if R_3 is a q-adic unit of negative character, at least one such p has **odd valuation in both R_3 and R_9**. This p may not be isolated from other factors, but those other factors cannot cancel its parity unless both low conductors contribute. This is not the false assertion of #256 that marked-factor incidences cannot collide.

An unconditional consequence: if gcd(R_3,R_9)=1 and the q-free part of either factor has negative character, the discriminant is nonsquare. For n=3249=57^2, q=19, exact multiplication determinants in Z[X]/Phi_3 and Z[X]/Phi_9 give:

| quantity | R_3 | R_9 |
|---|---:|---:|
| bit length | 9290 | 27872 |
| residue mod 19 | 15 | 3 |
| Legendre symbol | -1 | -1 |

The exact gcd is 1. This proves nonsquareness by (2), without computing any of the six other norms, without factoring the large norms, and without identifying p explicitly. The degree lies in the hard quarter (3*2048<=2*3249 and 4*3249<7*2048). This is a new route to an already-covered degree, not new finite degree coverage. #239 reported that full complementary isolation at n=3249 was unresolved in its experiment; the projected complement avoids that requirement.

To reproduce, accumulate the 9 residue classes of exponents modulo X^9-1 in L F_n, then reduce each shifted column by Phi_d=X^(2d/3)+X^(d/3)+1. The integer determinant of multiplication is exactly the norm. Bareiss elimination and gcd suffice.

## 3. Forcing a collision outside low leading bands

For m>=1 put L_m=lcm(1,...,m), J_m=sum_{j=1}^m (L_m/j) X^(j-1), and C_d(m)=Res(Phi_d,J_m) for d=3,9. For a prime p<=n, p not dividing n, write p^e<=n<p^(e+1), m=floor(n/p^e), so m<p. The leading-band congruence from #151/#202 (or direct denominator inspection) is A mod p = scalar * H_m(X)^(p^e), H_m=X J_m/L_m. Thus a simultaneous divisor p of R_3,R_9 must divide gcd(C_3(m),C_9(m)); p>m and p!=3. This holds at every exponent e, not just the first band.

Exact computation for every 1<=m<=1800, stripping gcd(C_3,C_9) of the primes dividing L_m, yields the only nontrivial remainders

    m=2: 3; m=5: 19; m=10: 19.

The m<=5 cases overlap #256; the extended cutoff and its combination with (3) are the contribution here. This is an exhaustive finite computation on leading digits, not a finite search over n. The p=3 case is separately handled below; the m=2 remainder cannot supply a prime not dividing n.

For q>9 prime and n=9q^2, the leading q-band has e=2, m=9. In the residue field the scalar L/q^2 is raised to the even degree of Phi_d, the exponent q^2 is odd, and the norm of X is 1. Therefore, provided the norms are units,

    (R_d/q)=(C_d(9)/q), d=3,9.                                 (4)

Here C_3(9)=3109591 and C_9(9)=98481394090065580021 (exact determinants). In particular, for any prime q>9 satisfying

    (C_3(9)/q)=(C_9(9)/q)=-1,  (3/q)=(19/q)=+1,                (5)

a hypothetical square discriminant forces a prime p!=q with (p/q)=-1, both valuations odd, and either p>n or floor(n/p^e)>1800. Indeed p=3 cannot be negative, p=q is excluded by definition, and all remaining primes p<=n in bands <=1800 would have to equal 19, which also has positive character. This covers second, third, and all leading bands through 1800 simultaneously, including singular cases.

For q=599, n=3229209, (5) holds, the degree is hard, and any leading digit at p<=n is <sqrt(n)=1797 because m<p and mp<=n. Thus the hypothetical square forces an above-degree collision: p>n and (p/q)=-1 with odd valuations in both actual R_3,R_9. No claim that such a prime exists or that n=3229209 is a new covered degree.

There are infinitely many hard-quarter degrees satisfying (5). Set M=4*3*19*C_3(9)*C_9(9)=69822003334422014685822561708. The checked prime 599 is coprime to M, and quadratic reciprocity (multiplicatively, no primality of the two constants required) shows that all primes q=599 mod M have (5). By the classical prime number theorem in a fixed arithmetic progression, each sufficiently large interval [sqrt((3/2)2^k)/3,sqrt((7/4)2^k)/3) contains a prime in that progression, because the endpoint ratio is fixed and >1. The corresponding n are hard. This infinite-family statement uses the classical PNT in AP, not merely Dirichlet existence (which alone would not guarantee the dyadic interval). For this infinite family the uniform conclusion is the cutoff 1800, NOT necessarily p>n.

## 4. What is and is not contradicted in the #255 model

In the progression above, the actual q-free unit characters of R_3 and R_9 are negative. Thus the #255 construction with every supporting prime p=1 mod n cannot reproduce the actual factorwise characters: every such p has (p/q)=+1 and any additional square multiplier has q-free character +1. This is an obstruction to that particular abstract model as a model of the actual norms, not a refutation of #255's stated consistency result for its weaker list of constraints.

There remains a modified abstract assignment satisfying the projected q-row, the factorwise dyadic classes, and the residue-degree support condition. For q as in (5) choose a prime p>n with p=1 mod9, p=5 mod8, and (p/q)=-1; CRT and Dirichlet permit this. Give R_3,R_9 one incidence each at p. Choose another prime p'>n, p'=1 mod n and p'=5 mod8 for the remaining marked conductors 3q,9q (#96). Give these two factors one incidence each at p', and assign empty support elsewhere. Each prime has even total parity, all assigned residue degrees are 1, the mod-8 classes are as required, and the q-free unit characters match the actual ones (for q-containing conductors use #231). This construction does not assert equality to the actual norms, or matching their sizes or every additional unit restriction at other primes. It shows why projected reciprocity plus this low-band exclusion alone still cannot prove global nonsquareness: above-degree collisions with p split on the two active conductors but nonsplit modulo q remain possible in an abstract model.

The actual local-square example n=3579^2,p=19 in #256 is not excluded by the lemma. It is not a member of the progression in (5), and the lemma permits two q-free factors to collide. Nothing here asserts that a finite set of prime-local conditions suffices or that the product formula is independent of the global square assumption. The method also works for any odd q|n and cut, but does not guarantee a negative-character cut when 3 does not divide s or when n is a prime power.

## Verification and handoff

Standalone checker (Python 3.13.5, standard library only) PASS: all 1800 exact pairs of low-degree determinants and stripped gcds; the 3249 exact two-norm certificate; seed 599 and progression constants. Local replay 3.40 s, peak RSS 97544 KiB. Local script SHA256 b92de9a7dcf341998915652e32d8712ae5649d71a27539ddbcd95db20efe5449. Lean 4.36.0 now contains `Yamamura.Research.GlobalReciprocitySquareclassCut`: kernel-reduced exact hard-square control at `q=599`, negative 19-unit Euler certificates, band-exception comparisons, progression congruence, and checker dimensions. The norm-valuation/residue-degree theorem, Euler projection cut, exact determinant and gcd filtration, infinite hard-quarter progression argument, and modified abstract model remain unformalized. Local verification: PASS exact Python checker (all 1800 band determinant/gcd pairs, `n=3249` certificate, progression seed/modulus); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). No changes to Target/Result/graph/active route/verifier; no formal promotion or custom axioms. Draft per AGENTS.md.

    python3 Yamamura/Research/check_global_reciprocity_squareclass_cut.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

First formal goal: norm valuation divisibility by residue degree, including p ramified in the conductor; then Euler criterion yields the zero entries and the parity cut (2). Use monic multiplication determinant for the exact certificates and the #151/#202 band bridge. First unresolved mathematical goal: rule out the forced above-cutoff collision or prove a different witness for every surviving hard degree. No claim of a complete proof or of elimination of the entire residual set.
