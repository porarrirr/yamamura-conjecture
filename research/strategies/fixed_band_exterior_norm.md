# Fixed leading band: exterior-norm obstruction to singularity

Refs #1 (target, exploration), #2 (Frobenius compressed resultant), #11/#38 (singular lifting). Primary role: mathematical research; the coprime-powers group step is Lean verified, while exterior/root-bound arguments are not. This is a proof candidate, not a Lean-verified theorem. No route/graph/target change.

## Claim and proof

Let p be an odd prime, n≥p, q=p^e the largest power of p not exceeding n, m=floor(n/q) (1≤m<p), and assume gcd(n,p(p−1))=1. Write G_n=1+X+...+X^(n−1), H_m=Σ_{j=1}^m X^j/j over F_p. Clearing denominators in the localization Z_(p), qF_n mod p=H_m^q: only the terms k=jq survive and Frobenius applies. Therefore the normalized resultant R=Res(G_n,qF_n) is zero modulo p iff G_n and H_m have a common root in the algebraic closure. A common root α is neither 0 nor 1 (G_n(0)=1, G_n(1)=n≠0), and α^n=1.

Let P_m(X)=m H_m(X)/X over Q, a monic polynomial of degree m−1. For m=1 no common root exists. For m≥2 let L=lcm(1,...,m), A=L/m, C the companion matrix of P_m, and B=A C (integral). For 2≤d≤m−1 put
E_(m,d)=det(A^d I−∧^d B) ∈ Z,
where the compound matrix ∧^d B is indexed by d-subsets and its entries are the corresponding d×d minors.

**All E_(m,d) are nonzero.** Indeed H_m/X has strictly decreasing positive coefficients a_0,...,a_(m−1). If z were a root with |z|≤1, z≠1, then multiplying by 1−z gives
a_0=Σ_{j=1}^{m−1}(a_(j−1)−a_j) z^j+a_(m−1) z^m.
The triangle inequality is strict for |z|<1. Equality on the circle forces every summand to lie on the positive real ray, hence z=1 by the j=1 term. But H_m(1)>0. Thus every complex root of P_m has modulus >1. Triangularizing C over C shows eigenvalues of ∧^d C are products of d roots (with multiplicities); none is 1. A is nonzero, proving the assertion without an irreducibility assumption.

If α is a common root in characteristic p, let f be its monic irreducible polynomial over F_p of degree d. Its norm β=α^((p^d−1)/(p−1)) lies in F_p^×; β^n=β^(p−1)=1 implies β=1 by coprimality. If d=1 then α=1, excluded. Otherwise f divides P_m mod p. Its d conjugates form a submultiset of the roots of P_m mod p, and their product is β=1. Since p>m implies p∤A, triangularization over the algebraic closure yields E_(m,d)=0 mod p. This proves the necessary condition
p | ∏_(d=2)^(m−1) E_(m,d).
An empty product is 1. For every fixed m, this is an effective finite set of primes independent of n and e. For any fixed upper leading digit M, take the union of these sets. No hypothesis that P_m is irreducible or separable is needed.

## Exact classification for m≤7

The accompanying standard-library Python certificate constructs all integer determinants using fraction-free elimination, factors them by exact trial division, and extracts every degree-d norm-one irreducible factor for each candidate p>m. In F_p[X], take gcd(P_m,X^N−1), N=(p^d−1)/(p−1), then remove all factors dividing X^(p^(d/r)−1)−1 for prime r|d. The initial polynomial is squarefree since p∤N; all roots are nonzero and in F_(p^d). The remaining factor degrees are exactly d. The program checks that the product is either 1 or has degree d, so each nontrivial output is a single irreducible factor. Its order is computed exactly by stripping prime factors of N, verifying the final power and all prime-divisor reductions.

After discarding orders with gcd(order,p−1)>1, the following is the complete list of triples (m,p,order) under the stated coprimality hypothesis:
- (5,11,3)
- (6,19,5)
- (6,29,871=13·67)
- (7,17,9)
- (7,43,3500201), the last order prime.

Thus, for 1≤m≤7, R=0 mod p iff a listed pair (m,p) occurs and the corresponding order divides n. The converse holds because the verified factor has that order, its roots are not 1, and n a multiple forces G_n(α)=0. This is a singularity classification only, not a nonsquare classification.

### Consequence for prime-square degrees (pointwise, not density)

Let n=ell² with ell an odd prime, and p≤n with 1≤m≤7. If p∤n and p≠1 mod ell, the coprimality hypothesis holds. None of the five exact orders can produce singularity in its required band:
- order 3 at p=11 would require ell=3, n<p;
- order 5 at p=19 would require ell=5, n=25 in band 1;
- order 871 cannot divide a prime square;
- order 9 at p=17 would require ell=3, n<p;
- order 3500201 at p=43 would require ell=3500201, whose square is in band 1 (exact integer power comparison).

In particular every p<ell in these bands gives a nonzero resultant. At p=ell, m=1 and qF_n mod p=X^q so there is no singularity either. For p>ell with p≡1 mod ell, e=1 and m<ell; p−1<ell², so ord_(ell²)(p)=ell while ord_ell(p)=1. A root of order ell² has degree ell, exceeding m−1. Hence the only remaining possible singularity is a *linear* root α in F_p of order ell with H_m(α)=0. This last equivalence holds even for m>7 when p>ell and p≡1 mod ell.

More generally, for each fixed M, only finitely many pairs (ell,p) with p∤ell and p≠1 mod ell can be singular in bands m≤M: the exterior certificates give finitely many p, and ell must divide some p^d−1 with d≤M−1. This gives an effective threshold on ell, independently of any character-sum estimates.

This removes all non-linear singular lifts in the first seven bands for prime-square degrees. It does **not** imply the resultant is a nonsquare unit: e.g. n=121, p=7, m=2 gives G_n(-2)=(2^n+1)/3=1 mod 7, so the local class is square; n=289, p=11, m=2 gives G_n(-2)=6 mod 11, a nonresidue. Here disc(F_n)=(-1)^(n(n−1)/2) n Res(G_n,F_n); n and q^(n−1) are squares in these examples, and the leading coefficient factor of H_2 contributes a square. A degree-dependent sign argument, rather than just nonvanishing, remains essential.

## Verification and handoff

Replay: python3 Yamamura/Research/fixed_band_exterior.py
Local execution: Python standard library, 29 candidate (m,d,p) triples, 11 norm-one factors, exactly five surviving orders, five genuine singular seeds n=57,125,148941,2025,1067561305, and 611 independent full-degree gcd checks of qF_n against G_n for n=5,9,...,597 with p in {3,5,7,11,13,17,19,23,29,31,37,41,43,47} satisfying hypotheses and 2≤m≤7. All passed. Independent preliminary SymPy compound determinants and factor/order computations matched. Standard library replay took 2.55s, peak 96268 KB in this environment. The seed n=1067561305 is checked via the compressed gcd (not a full-degree calculation).

Lean 4.36.0 / lake / elan unavailable here; cache, standard unit tests, verifier and the small group-theoretic Lean candidate NOT RUN. The standalone coprime-powers step is kernel-checked in `Yamamura.Research.FixedBandNorm`. First remaining formal goal: norm of an n-th root in F_p has order dividing gcd(n,p−1). Then formalize compound matrix eigenvalue products and the strict triangle-inequality root exclusion, followed by a kernel-checked finite certificate for m≤7. Next commands:
lake exe cache get
lake env lean Yamamura/Research/FixedBandNorm.lean
python3 -m unittest discover -s tests
python3 scripts/verify.py

Remaining mathematical goal: for each prime-square ell² (and then general degrees), select a degree-dependent p for which the nonzero normalized resultant has quadratic character −1, or prove nonsquareness globally; this note does not settle that pointwise goal. The published reduction to discriminant nonsquareness is literature evidence, not a formal dependency here.
