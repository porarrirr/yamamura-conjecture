# Actual prime-square factorwise local escape at growing prime pools and fixed precision

Refs #1 (target/exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7545562576), #14/#23/#55/#96/#172/#253/#283/#284/#288/#294/#301/#305/#307/#308/#310/#311/#312/#313/#315/#318/#319/#320/#322/#323/#325/#326/#327/#328; concurrent #329 (37-adic tower). Primary role: refutation research of a local-test strategy, NOT refutation or proof of Yamamura. Credit #14/#55 for actual prime-square total-discriminant finite local escape, #96/#172 for dyadic factorwise signs, #294 for a growing pool on general square degrees, #325 for abstract finite-local models. The distinct scope is simultaneous individual actual norm escape on moving PRIME squares for a growing pool, and exact upper-norm congruence to 1 at arbitrary fixed precision. No novelty claim for the underlying finite-field resultant or dyadic sign identities.

## 1. Statements

Let q be an odd prime, n=q², L=lcm(1,...,n), A=L F_n with F_n=1+sum_{j=1}^n X^j/j. Set R=Res(Phi_q,A), S=Res(Phi_(q²),A). These are positive integers, and [disc(F_n)]=[RS] (the fixed square-degree resultant bridge).

**Theorem A (actual fixed precision).** For each fixed positive integer T there exists a fixed modulus M_T and threshold Q_T such that for every prime q>Q_T with q=1 mod M_T, S=1 mod T. At every odd p|T both R and S are p-adic unit squares. If n is in the hard dyadic quarter, both are also 2-adic unit squares. Both are q-adic unit squares, including the moving ramified prime q. More precisely, for each p^a|T, the lower norm R mod p^a is one of an explicit finite list of unit constants indexed by the truncated leading digits of n in base p, independent of q.

**Theorem B (growing actual factorwise escape, unconditional).** For X=2^(j/2) with integer j sufficiently large, let B=floor((log log X)^(1/3)), using natural logarithms. There exists a prime q in [sqrt(3/2) X,sqrt(7/4) X) such that both R and S are local squares at every prime p<=B and at q. Moreover, for any fixed T the prime can be chosen with S=1 mod T and the additional local squares of Theorem A. In fact the count is asymptotic to the interval's logarithmic integral divided by phi of the explicit combined modulus below. This is a lower bound on the scale needed for individual local nonsquare witnesses, not an upper bound on witnesses nor new degree coverage.

Theorems A/B concern actual cyclotomic resultants, not integers constructed to mimic their valuations. They do not assert that either norm is a rational square; they rule out a fixed finite collection of local nonsquare tests as a universal method to exclude the D=1 branch, even with the moving ramified prime included. A growing pool on the scale B above also cannot suffice.

## 2. Fixed precision: finite harmonic polynomial and a rootwise norm formula

Fix a prime p, precision a>=1, and let e=floor(log_p n)>=a. Put t=p^(e-a+1), m=floor(n/t), so p^(a-1)<=m<p^a. The rational p-integral polynomial
    B_m(Y)=sum_{j=1}^m (p^(a-1)/j) Y^j
has at least one unit coefficient (j=p^(a-1)). Direct coefficient valuation gives
    p^e F_n(X) = B_m(X^t) mod p^a.
Indeed a term with index k not divisible by t has v_p(p^e/k)>=a; the constant also vanishes. For q!=p, raising primitive q- or q²-th roots to t permutes them. Write u=L/p^e, a p-adic unit. The resultant congruence therefore gives
    R_d = u^phi(d) Res(Phi_d,B_m) mod p^a, d=q,q².
This is an actual norm congruence at every precision, with no nonsingularity hypothesis needed.

Take a finite Galois extension K/Q_p splitting all the finitely many B_m for this (p,a), write O_K for its integers, and choose E divisible by the exponent of (O_K/p^a O_K)^* (also divisible by the exponent for Z_p/p^a). Choose q=1 mod p^a E. In the following q is also greater than a fixed threshold for all finitely many nonunit roots and inverses of nonintegral roots. For a fixed B_m, write b for its leading coefficient and alpha for its roots counted with multiplicity. Split the roots into v_p(alpha)>0 (including zero), v_p(alpha)=0, v_p(alpha)<0. For the last group use beta=alpha^(-1). Since Phi_q and Phi_(q²) are reciprocal and have even degrees, the resultant is exactly
    Res(Phi_d,B_m) = c^phi(d) product_gamma Phi_d(gamma),
where c=b product_{v_p(alpha)<0} alpha, and gamma runs over integral roots and inverses beta of nonintegral roots. The Gauss norm identity max_i |coeff_i(B_m)|_p = |b|_p product_alpha max(1,|alpha|_p)=1 proves c is a unit. The product is valid including all multiplicities, and no division by a potentially zero B_m(1) is used. Thus c^phi(d)=u^phi(d)=1 mod p^a O_K.

For unit gamma, gamma^E=1 mod p^a and q=1 mod p^a E. In the finite ring both
    Phi_q(gamma)=sum_{i=0}^{q-1} gamma^i
    Phi_(q²)(gamma)=sum_{i=0}^{q-1} gamma^(qi)
are 1: q-1 is a multiple of p^a E, so the initial full periods sum to zero, and the final term is 1. For a nonunit gamma, gamma^q=0 mod p^a once q is sufficiently large (the finite set of gamma is fixed). Hence Phi_(q²)(gamma)=1 mod p^a, while Phi_q(gamma)=(1-gamma)^(-1) mod p^a. The latter holds because (1-gamma) is a unit and gamma^q=0. Therefore
    S=1 mod p^a,
    R=C_(p,a,m) mod p^a,
    C_(p,a,m)=product_{gamma nonunit}(1-gamma)^(-1).
The constant lies in Q_p by Galois invariance and in 1+p Z_p since it is congruent to 1 modulo the maximal ideal of O_K. All congruences descend to Z_p because p^a O_K intersects Q_p in p^a Z_p. In particular R and S are unit squares for p odd. Combining the finite moduli p^a E gives M_T (include 2 if desired); q>T ensures p!=q.

At p=q, q²F_n is 1 modulo q after evaluation on either conductor (the only q-unit coefficient is X^(q²), whose value is 1). Both norms are therefore u^phi(d)=1 mod q, where u=L/q²; Fermat or even degree gives the local square. For p=2 the next section gives the needed mod-8 lower norm on the hard quarter; the fixed-precision upper result itself needs no dyadic hypothesis.

## 3. Independent hard-quarter dyadic factor proof (credit #96/#172)

For q>=5 let n=q² be in [3*2^k/2,7*2^k/4), k>=3. Put y=X^(2^(k-2)). The actual 2^k F_n modulo 8 is
    y^4 + 2y² + 6y^6 + 4(y+y³+y^5) = y^4(1+2C)
with C=y^(-2)+3y²+2(y^(-3)+y^(-1)+y).
Here y is a unit on primitive odd-order roots, and raising X to 2^(k-2) permutes them. Its norm y^4 is 1; the scaling L/2^k contributes an odd even power, 1 mod 8. In either cyclotomic algebra, the determinant expansion gives N(1+2C)=1+2Tr C+4e_2(C) mod 8, with 2e_2(C)=(Tr C)^2-Tr(C²) in the integer algebra.

For d=q, all the nonconstant exponents in C have trace -1, so Tr C=-10. Modulo 4, C²=y^(-4)+6+9y^4; since q>=5 neither exponent ±4 is a multiple of q. Thus Tr(C²)=6(q-1)-10=6q-16 mod 4, congruent to 2 mod 4. Hence e_2(C) is odd and the determinant is 1 mod 8. For d=q², the trace of each exponent in C and of ±4 is zero, and Tr(C²)=6q(q-1)=0 mod 4. Thus e_2(C) is even and the determinant is again 1 mod 8. Both actual factors are local squares, individually, on the hard quarter. This is an independent derivation of the known factorwise class, not the novelty claim.

## 4. Uniform growing pool

For a real B>=3 define
    M(B)=lcm(2, {p : 3<=p<=B prime},
                   {p^f-1 : 3<=p<=B prime, 1<=f<=p-2}).
For q>B with q=1 mod M(B), and any odd p<=B, write p^e<=n<p^(e+1), m=floor(n/p^e)<p. The leading harmonic polynomial h_m=sum_{i=1}^m Y^i/i over F_p has zero as a simple root and all other roots in extensions of degrees f<=m-1<=p-2. For any nonzero root alpha, its order divides p^f-1, hence alpha^q=alpha and alpha^(q²)=alpha. If alpha!=1, Phi_q(alpha)=(alpha^q-1)/(alpha-1)=1 and Phi_(q²)(alpha)=Phi_q(alpha^q)=1. At alpha=1 both equal q=1 mod p; at zero both are 1. Repeated roots cause no issue. Since q=1 mod p-1, the leading coefficient 1/m and denominator-clearing unit contribute 1 in the resultant, as do Frobenius and scaling. This proves exactly R=S=1 mod p, using actual norms. The case m=1 uses the same leading-coefficient reasoning (p-1 is included in M(B)).

The modulus satisfies
    log M(B) <= log 2 + sum_{3<=p<=B}(log p + sum_{f=1}^{p-2} f log p)
              <= (1/6+o(1)) B³
as B tends to infinity, by the classical prime number theorem and partial summation, sum_{p<=B} p² log p=(1/3+o(1))B³. With B=floor((log log X)^(1/3)), and the fixed additional modulus M_T from section 2, M*=lcm(M(B),M_T) <= (log X)^(1/4) for all sufficiently large X. Classical unconditional Siegel-Walfisz (uniform prime number theorem in arithmetic progressions for moduli bounded by a fixed power of log X) gives
    pi(sqrt(7/4)X; M*,1)-pi(sqrt(3/2)X; M*,1)
       = (li(sqrt(7/4)X)-li(sqrt(3/2)X))/phi(M*) + O(X/(log X)^3).
The main term is >> X/(log X)^(5/4), so is positive eventually and dominates the error. Endpoint equality at the upper end cannot occur for an odd integer q and large integer j. This proves B with the fixed-precision conditions simultaneously, for every sufficiently large j. The analytic input is classical unconditional Siegel-Walfisz; the eventual threshold is not claimed effective. No use of RH/GRH or zero-sum estimates.

## 5. Scope, verification, and remaining obligations

This is an actual-factor obstruction, strictly stronger in its stated dimensions than merely knowing RS is locally square at fixed primes. In particular, for any fixed T there are arbitrarily large hard-quarter prime squares where the actual upper norm is indistinguishable from the integer 1 modulo T and both factors have trivial local squareclasses at the chosen pool and q. It does NOT rule out actual global relations, increasing precision at q used in #311/#322, degree-adaptive primes at larger scales, or sharp height/radical estimates. It does not exhibit a counterexample to Yamamura, or exclude global D=1. The first unresolved goal is a pointwise nontrivial kernel witness beyond these scales or a global arithmetic obstruction to both norms being squares. Under D>1, #301/#328 still require a contradictory upper bound on residual common odd-prime mass, including fully split shallow lifts. For general composite roots, full valuation-matrix column-sum nonvanishing remains open.

Local Python 3.13.5/SymPy exact resultant controls: 20 actual mod-p factor checks, 18 higher-precision actual pairs in the monomial-reduction case, 8 dyadic hard-quarter factors, all PASS. This is not a computational proof of the theorem; the general fixed-precision proof handles unit roots using the finite-ring argument. See Yamamura/Research/check_prime_square_factorwise_local_escape.py. Lean 4.36.0 now contains `Yamamura.Research.PrimeSquareFactorwiseLocalEscape`: kernel-reduced exact odd-prime modulus congruences, monomial truncation digits, lower fixed-precision unit residues, hard dyadic quarter controls, and independent-control dimensions. Coefficient truncation and resultant permutation, reciprocal resultant factorization, Gauss norm, periodic finite-ring geometric sums, and the Siegel-Walfisz interface remain unformalized. Local verification: PASS exact Python/SymPy replay (20 actual mod-p factor checks, 18 higher-precision actual pairs, 8 dyadic hard-quarter factors); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). First remaining formal goals: coefficient truncation and resultant permutation; reciprocal resultant factorization and Gauss norm; periodic finite-ring geometric sum; then import a precise Siegel-Walfisz interface. No graph/STATUS/Target/Result/route/verifier changes. Candidate status only, draft per AGENTS.md.


**Concurrent review through #331:** #330 gives another certified ramified tower. #331 independently proves factorwise local escape for genuine prime squares at a much stronger growing cutoff along an unbounded sequence, including arbitrary reduced root progressions. Credit #331 for the overlapping growing-pool obstruction; Theorem B here does not improve its cutoff. The distinct features here are eventual coverage of *every* dyadic root window via Siegel-Walfisz and Theorem A's exact upper norm congruence to 1 at arbitrary fixed precision, together with the explicit lower norm residue constants. No global progress claim.

## Lean periodicity input

`Yamamura.Research.FiniteRingPeriodicityInput` kernel-checks the finite-ring inputs: power periodicity `x^(a + k·e) = x^a` when `x^e = 1` (the finite-ring exponent-window reduction), resultant root-product permutation invariance, and exact exponent reduction through a period. Registered as graph node `finite-ring-periodicity-input`. The reciprocal resultant relation, coefficient truncation assembly, and Siegel–Walfisz interface remain unformalized.
