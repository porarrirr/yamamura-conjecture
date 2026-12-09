# Exact residue-degree extraction by coset-transversal products of actual harmonic values

Refs #1 (target/exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7545711248), #231/#235/#251/#253/#254/#255/#262/#268/#270/#283/#284/#288/#301/#305/#307/#308/#310–#313/#315/#318–#320/#322/#323/#325–#331. Primary role: mathematical research. Candidate prose proof, not a complete solution. Credit #231 for residue-degree divisibility, #253/#254 for coset compression and relative coefficient ideals, #262/#268/#270 for cross-index/content of differences, #301/#327/#328 for common-support budgets, #305/#312 for the prime-square lift filter. The construction below uses products of actual Galois conjugates (not differences or auxiliary cyclotomic seeds) and extracts the entire residue-degree-normalized valuation as a rational integer coefficient gcd.

## 1. Exact content theorem, including ramification

Let K/Q be a finite abelian extension of degree g, G its Galois group, alpha a nonzero algebraic integer, and R=|N_(K/Q)(alpha)|. Let H<=G have order h and choose a transversal T of G/H. Set

    beta_T = product_(sigma in T) sigma(alpha),
    C_T = max {positive integer c : beta_T belongs to c O_K}.

C_T is the gcd of the coordinates of beta_T in any integral basis. It is positive since beta_T is nonzero. It depends on the transversal, but the following assertions do not.

**Theorem A.** For every prime p, h v_p(C_T)<=v_p(R), i.e. C_T^h divides R. If H is contained in the decomposition subgroup D_p, then for *every* transversal,

    v_p(C_T) = floor(v_p(R)/h).                              (1)

In particular, if h divides the residue degree f_p, equality without the floor holds. If p is unramified and H=D_p, this gives v_p(R)=f_p v_p(C_T).

Proof. N(beta_T) has absolute value R^(g/h). The integrality of beta_T/C_T gives C_T^g | R^(g/h), proving the first assertion. In an abelian extension all primes above p have the same D_p, ramification index e and residue degree f, with |D_p|=ef. Normalize each ideal valuation a_P=v_P(alpha) by v_P(p)=e. Fix a prime Q above p. As sigma ranges over T, sigma^(-1)Q runs through all primes P above p, each exactly ef/h times: this is the coset count for H<=D_p. Hence

    v_Q(beta_T) = (ef/h) sum_(P|p) a_P
                = (e/h) v_p(R).

This number is independent of Q. An algebraic integer lies in p^k O_K precisely when every valuation above p is at least e k. This proves (1). The norm valuation is divisible by f, so if h|f the floor is redundant. No condition on root simplicity, splitness, heights, or small-prime valuations is used.

**All-transversal refinement.** Let C_H^*=gcd_T C_T (a finite gcd), and let the H-orbits of primes over p be O. Then

    v_p(C_H^*) =
       floor( (f/|H intersect D_p|) * sum_O min_(P in O) a_P ).   (2)

To see this, for a fixed Q each H coset permits precisely the primes in one H-orbit as sigma^(-1)Q. Each orbit occurs in |D_p|/|H intersect D_p| H cosets, because |HD_p|/|H| has that value. Choices of representatives in different cosets are independent, so the least possible valuation at Q is that count times the sum of the orbit minima. The expression is independent of Q. Taking min over Q and all T, then dividing by e and flooring, proves (2). In the fully split case it says that p can survive every transversal exactly when some whole H-orbit of roots has positive valuations. A single isolated simple root is deliberately not detected by this compression.

## 2. Prime-square cancellation: exact nontrivial-residue-degree sector

Take q odd prime, n=q^2, L=lcm(1,...,n), A=L F_n. For d=q,q^2 let alpha_d=A(zeta_d), R_d=N(alpha_d), and C_(d,h) be the content from any fixed transversal of the unique subgroup of order h in (Z/dZ)^*. These are actual positive nonzero norms as in #231/#253; they are odd q-units. Use the established lift filter from #253/#305/#307/#312: if p|R_(q^2), then p!=q and ord_(q^2)(p)=ord_q(p).

Let p be a prime of common odd valuation, B=ord_q(p). Then B is odd by residue-degree divisibility. If B>1, choose any odd prime ell|B. By Theorem A at both layers,

    v_p(R_q)=ell v_p(C_(q,ell)),
    v_p(R_(q^2))=ell v_p(C_(q^2,ell)).                        (3)

Thus all depths and parity of both valuations are recovered from much shorter products of Galois conjugates. Both content valuations must be odd. More generally, for a lower odd-valuation prime with ell|ord_q(p), a nonlifting p is already private by #305; for a lifting p, a mismatch of the two content parities is a genuine discriminant witness (also when the upper valuation is zero). The norm product is not replaced by an auxiliary model.

Put

    G_q = product_(ell odd prime, ell|(q-1))
               gcd(C_(q,ell), C_(q^2,ell)).

Then the squarefree product D_ns of all common odd-valuation primes with B>1 divides G_q. This holds without assuming RS square. In particular all these primes are excluded if every lower C_(q,ell) is a square, or if G_q=1. The stronger square-content condition works because ell is odd; it is not an assertion that individual norm nonsquareness implies independence. The exact same theorem describes upper/lower repeated valuations on this sector, even when both valuations exceed their residue degree.

Under the RH/Dirichlet GRH and nontrivial-common-kernel assumptions of #301, a hypothetical square has the above-degree common log mass at least c1*q - O(q^(2/3) tau(q-1) log q) - O(1), c1=0.292162488880... . Therefore the mass of common odd primes p>q^2 with B=1 is at least this bound minus log G_q. One may replace G_q by the product of lower contents for an upper bound, without evaluating the upper norm. This isolates a precise *actual* obstruction to nonsplit cancellation, rather than changing the GRH test weight or improving a numerical constant. No universal estimate of log G_q is proved. For B=1, Theorem A's exact choice is the trivial H, whose product is the full rational norm; fully split collisions remain. D=1 is not eliminated.

## 3. Explicit harmonic coefficient formula and safe-prime quadratic compression

Write c_j = L * [j=0] + sum_(1<=i<=q^2, i=j mod q) L/i for j=0,...,q-1. Thus alpha_q=sum c_j zeta_q^j. The same definition with any n divisible by q works. The elements zeta_q,...,zeta_q^(q-1) form an integral basis: they are a unimodular replacement of 1,zeta_q,...,zeta_q^(q-2) using sum_(j=0)^(q-1) zeta_q^j=0.

For each representative a of (Z/qZ)^*/H, permute c_j by j -> a j mod q, and multiply these vectors by cyclic convolution in Z[X]/(X^q-1). If the resulting vector is b, the actual content is exactly

    C_(q,h) = gcd_(1<=j<q) |b_j - b_0|.                      (4)

The quotient to Z[zeta_q] is a ring map; subtracting the constant coefficient from every nonconstant coefficient computes its coordinates in the basis just specified. Thus (4) uses the full actual lower harmonic value, not its leading congruence. One may remove each intermediate coefficient gcd and accumulate the removed scalars without changing the final content.

For safe q=2r+1 with r an odd prime, take H of order r and representatives 1,-1. This is permitted because -1 has order two and is outside H. Then beta=alpha_q conjugate(alpha_q), and b_k=sum_j c_j c_(j+k), indices cyclic mod q. Consequently

    C_(q,r) = gcd_(1<=k<q) (1/2 sum_(j=0)^(q-1)
                                           (c_j-c_(j+k))^2).  (5)

Indeed b_0-b_k equals half the displayed sum of squares. This gives an exact all-depth valuation formula for p of order r from a gcd of explicit *quadratic* harmonic expressions, instead of the order-(q-1) full norm. For such p, v_p(R_q)=r v_p(C_(q,r)). No upper norm evaluation or prime factorization of R_q is needed to establish absence of this whole residue-degree sector when the gcd is 1. This differs from the #308/#312 exclusion only below q^2: (5) is valid at arbitrarily large p, including shallow lifting primes, with no p bound.

## 4. General composite-square conductors

For every d|n, d>1, use K=Q(zeta_d), alpha=A(zeta_d), and the standard power integral basis. For a prime p, let D_p be the decomposition subgroup, f its residue degree. If f is even the column parity M_(p,d) is zero. If f>1 is odd, choose any odd prime ell|f and an order-ell subgroup H<=D_p (Cauchy's theorem). Theorem A gives exactly

    M_(p,d) = v_p(C_(d,H)) mod 2.

This includes ramified primes when their residue degree has such an odd divisor. For p not dividing d, D_p is the cyclic subgroup generated by p mod d, so no choice of a number-field embedding or p-adic precision is required. Precompute one content for every order-ell subgroup H of the finite unit group; only those contained in D_p are used for exact extraction. For f=1 retain the original norm parity. Thus rows are preserved across *all* columns and not just a selected submatrix; the all-column sum is still the actual discriminant parity at odd square n. The theorem does not assert a nonzero row sum or remove f=1 ramified/unramified contributions. In particular a whole degree-one sector can remain even if every compressed content is a square.

## 5. Exact arithmetic checks and limits

Standalone Python 3.13.5 checks (2.07 s, 96772 KiB):
- Actual positive-content control n=15, d=5 (not an odd square): C_(5,2)=4019, R_5=6398593347412151123221, v_4019(R_5)=2 and v_4019(C)=1. Computed independent full multiplication determinant and tested primality/order.
- Synthetic alpha=-1+4 zeta_7+5 zeta_7^2+zeta_7^3: norm 10648, order-three content 22, v_11(norm)=3, v_11(content)=1, autocorrelation identity verified. This is not an actual harmonic value or a Yamamura counterexample.
- For the five genuine hard prime-square roots q=7,29,41,59,83, the only odd prime divisor of q-1 is respectively 3,7,5,29,41, and the actual lower content is 1 in every case. Thus *all* primes of odd residue degree >1 are excluded from the lower norm in these examples, without a prime cutoff. This excludes such primes even to positive even valuation when their residue degree is divisible by the tested ell. Independent quadratic autocorrelation checks at the three safe primes q=7,59,83 agree. At q=5 the odd nonsplit sector is empty by q-1=4. Also the actual d=7 content at n=441 is 1. All these degrees are already within the #250 finite range; no new globally solved degree claimed.
- Code uses exact cyclic convolution and coefficient gcd, with independent Bareiss norm checks only for the two small positive controls. No upper norm or giant full resultant computed.

Verification: Lean 4.36.0 now contains `Yamamura.Research.OddResidueDegreeContent`: kernel-reduced exact positive-content valuation control, synthetic content valuation factorization, five hard prime-square degrees and dyadic-quarter inequalities, odd-part parameter extraction, and safe-prime row arithmetic. The integral-basis content theorem, coset multiplicity, ideal norm valuation formula, cyclic-convolution contents, autocorrelation identity, and actual content computations remain unformalized. Local verification: PASS exact Python checker (actual/synthetic positive-content controls, five hard prime-square exclusions, composite control); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). No Target, Result, proof graph, STATUS, route or verifier changes.

Remaining mathematical goal: bound the actual G_q (or prove it is 1) uniformly, and then exclude fully split common odd support p=1 mod q^2 and D=1 by a genuinely new argument; for composites handle the f=1 sector and the simultaneous parity sum. Neither #310/#312 spectral obstruction nor #331's growing local-square blind zone is claimed overcome. First formal obligation: integral-basis content and coset multiplicity, then the ideal norm valuation formula, and finally (4)/(5). Replay:

    python3 Yamamura/Research/check_odd_residue_degree_content.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## Lean coset content input

`Yamamura.Research.CosetContentInput` kernel-checks the coset-content inputs: common divisors pass to gcd and gcd divides each argument, base divisibility raising to powers `a∣b → a^n∣b^n` (the `C^h ∣ R^h` content-power input, in `ℕ` and general commutative monoids), and rotation invariance of periodic range sums (the cyclic convolution input). Registered as graph node `coset-content-input`. Integral-basis content extraction, ideal-norm valuation exactness `v_p(C) = ⌊v_p(R)/h⌋`, and the full cyclic convolution identity remain unformalized.
