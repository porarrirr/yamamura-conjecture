# Exact odd/odd parity extraction in the actual real relative matching field

Refs #1 (target/exploration; scope comment 7549223591), #235/#253/#268/#305/#340/#341/#345/#346/#348/#352/#356/#358–#370. Primary role: mathematical research. Branch suffix changed to avoid an existing branch. Credit #366 for the real relative norm and ordinary matching ideals, #362 for exact common-support pencil contents, #369 for true-zero versus trace-excess separation, and #370 for relative cross indices. The delta below is parity-reduced matching and its exact threshold formula; no priority claim for the underlying norm compression or all-cross counting.

## 1. Actual fields and parity ideals

Let q be any odd prime, n=q², L=lcm(1,...,n), A=L(1+sum_{j=1}^n X^j/j).
Let K=Q(zeta_q+zeta_q^-1), E=Q(zeta_(q²)+zeta_(q²)^-1), G=Gal(K/Q). Put B(z+z^-1)=A(z)A(z^-1),
a=B(zeta_q+zeta_q^-1), c=N_(E/K)(B(zeta_(q²)+zeta_(q²)^-1)).
By transitivity and conjugate pairing, N_K(a)=U=Res(Phi_q,A), N_K(c)=V=Res(Phi_(q²),A). These are positive nonzero actual norms, not auxiliary seeds. Modulo q, A(X)=(L/q²)X^(q²), so a,c are units at the only ramified rational prime q in K.

For a nonzero integral ideal I define I_odd=prod_{P} P^(v_P(I) mod 2). This is an ideal squarefree kernel, not the radical of I and not the principal ideal of the rational squarefree kernel. Define
    Aodd=((a))_odd, Codd=((c))_odd,
    J_sigma=sigma(Aodd)+Codd,
    W=prod_{sigma in G} N_K(J_sigma).
The norms here are positive ideal norms, and the sum of ideals has minimum valuations. Let sf denote the positive squarefree kernel of a positive integer.

**Theorem.** For each rational p != q let f be its residue degree in K, and r_p,s_p the numbers of primes P over p with odd v_P(a),v_P(c), respectively. Then
    v_p(W)=f² r_p s_p,
    sf(W)=gcd(sf(U),sf(V)).
The second identity holds globally, without a squareness hypothesis. In particular UV square implies sf(W)=sf(U)=sf(V)=D, including D=1. This is exact parity extraction, not merely a support inclusion.

Proof. For fixed sigma, v_p(N(J_sigma))=f sum_{P|p} (v_{sigma^-1 P}(a) mod 2)(v_P(c) mod 2). Each pair P,Q of primes over p is matched by exactly f automorphisms (transitivity, unramified stabilizer order f). Sum over sigma. Independently v_p(U) mod 2 = f r_p mod 2 and v_p(V) mod 2 = f s_p mod 2 by the ideal norm formula. Since f² r_p s_p mod 2 is the product of those two parities, the claimed squarefree identity follows prime by prime. At q everything is a unit. Both split and nonsplit primes are included; when f is even none contributes to the rational odd/odd kernel. When f is odd, reduce the matching counts on the cyclic prime set G/D_p modulo 2; their sum has exactly the desired parity. This makes no assumption of isolated roots, squarefree norms or matching all primes by one automorphism.

## 2. Relation to exact common-zero and aligned collision indices

Let I_sigma=(sigma(a),c), C_sigma=N(I_sigma) as in #366. Since min(i,j) >= (i mod 2)(j mod 2), J_sigma contains I_sigma, hence W divides prod C_sigma. It need not divide lcm C_sigma. The latter is only a max matching, not an all-pair sum.

More strongly W divides the prime-to-q true common-zero index H0 of #369 and thus its aligned index I0: at each p!=q in an unramified splitting completion, for each real lower x and lower base z, write d_y=v_p(B(y)) for upper lifts y^q=z (notation denotes real inversion classes), and h_x=v_p(B(x)). Relative norm gives v_p(c_z)=sum_y d_y. If h_x and that sum are odd, at least one d_y is positive, so
    (h_x mod 2)((sum_y d_y) mod 2) <= sum_{y^q=z} min(h_x,d_y).
Sum over x,z. The left sum equals v_p(W): each prime of K occurs f times among its embeddings. The right sum is the all-cross exact common-zero depth of #369/#362. This proves the divisibility, not a new estimate on H0. For p with odd valuation in both actual norms, #253/#305's lift filter gives f=ord_q(p)=ord_(q²)(p) odd, so under UV square, prod_{p|D} p^(ord_q(p)²) divides W and H0. Credit #359/#369 for the weighted lower bound on the old indices. The new part is the exact parity kernel and the removal of even-valuation false positives before projecting to Q. In particular, testing the squarefree kernel of W (rather than rad of an aligned or true-zero index) detects odd/odd support exactly. A square W does not imply W=1, nor does it imply UV square absent additional information.

## 3. Exact local threshold algorithm

No factorization of the full rational norms is necessary to recover the matching at a specified p != q. For h>=0 define A_h=((a):(p^h))+(p) and C_h=((c):(p^h))+(p) in O_K. These are products of exactly the primes over p with valuations >h, since p is unramified. Write J_sigma,p for the p-primary part of J_sigma. As an equality of fractional ideals (the right side is integral),
    J_sigma,p = prod_{h,k>=0} (sigma(A_h)+C_k)^((-1)^(h+k)).
All nonunit factors occur in a finite rectangle. At each P the exponent on the right is the product of the alternating sums of 1 over h<a_P and k<c_P; it equals (a_P mod 2)(c_P mod 2). This is an exact threshold formula, not the parity of min(a_P,c_P). It allows parity extraction from local ideal membership/Hensel valuations, while avoiding global prime-ideal factorization. To enumerate all p still requires an independently certified candidate set or factoring a suitable global support index; no complexity or height advantage is asserted.

In the power basis of O_K=Z[zeta_q+zeta_q^-1], factor the real cyclotomic polynomial modulo p and Hensel lift its distinct factors. Reducing a and c modulo a lifted factor computes v_P as the minimum coefficient valuation, because the corresponding local algebra is unramified. Increase precision until no remainder is zero mod p^k. Substitute T_s(X) in a for sigma, with T_s the usual real cyclotomic recurrence. This evaluates the threshold formula on actual values; even at split primes the parity kernel does not assume one valuation-one root. For example q=5,p=31 the lower real valuations are [1,1], while upper valuations are [0,0]; rational lower valuation is even although both lower prime ideals occur in Aodd.

## 4. Verification and limits

Exact local Python 3/SymPy 1.14 replay: 69,904 synthetic cyclic valuation-vector pairs (including repeated valuations), 135 actual rows for q=3,5,7 and primes 2<=p<200 excluding q, 57 nonsplit rows, two rows with a positive norm valuation. All six exact norms checked against independent full cyclotomic resultants. No actual odd/odd collision was found in this bounded sample; the synthetic tests are not harmonic examples. No new degree coverage. The script computes the actual fixed constant 1 and both actual norms, and verifies the signed threshold formula and weighted correlation identity. Committed script is transcribed from local replay.

Lean 4.36.0 now compiles `Yamamura.Research.PrimeSquareParityMatching`: kernel-checked parity-overlap inequalities, cyclic matching counts, weighted parity arithmetic, exact hard prime-square dimensions, and replay dimensions. Ideal odd kernels, Galois matching, unramified prime norm enumeration, common-zero indices, signed threshold colon ideals, squarefree-kernel extraction, and actual resultant bridge remain unformalized. Local verification: PASS exact Python/SymPy checker (69,904 synthetic valuation pairs, 135 actual prime rows including 57 nonsplit and 2 nonzero rows, six independent norm comparisons); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. Draft per AGENTS.md. First remaining formal gap: ideal parity and unramified prime norm enumeration. First mathematical gap: prove sf(W) cannot equal both actual kernels, or prove a uniform sufficiently small eligible odd mass together with an independent actual nonsquare theorem (and no unproved analytic assumptions). D=1 remains open; exact extraction alone cannot exclude it. No Target/Result/proof graph/STATUS/route/verifier changes.

Replay:
    python3 Yamamura/Research/check_prime_square_parity_threshold.py
    lake exe cache get
    lake env lean Yamamura/Research/PrimeSquareParityMatching.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## 5. Concurrent review through #388

After opening #389, the new PR list showed #377, #381, #382 and #383. Credit #383 for the same exact relative parity ideal and weighted kernel formula, #381 for its stronger direct/relative square-quotient theorem, #377 for Farey ratio parity extraction, and #382 for polarized depth energy. No claim of a new kernel theorem relative to these PRs. The distinct contribution of #389 is the signed two-threshold colon-ideal formula and its independent Hensel factor replay (including nonsplit local rows). Prefer integrating this component with #383 rather than duplicating the shared theorem. Renamed the checker to avoid a path conflict with #383. The replay selects a sufficient precision using exact norm valuations; the mathematical algorithm can instead increase precision adaptively. No additional global proof obligation is discharged.

## Lean verification status

`Yamamura.Research.PrimeSquareParityMatching` now compiles under Lean 4.36 and is kernel-checked: parity overlap bound `(a%2)(b%2) ≤ min a b`, the group convolution identity `Σ_s Σ_x a(s⁻¹x)b(x) = (Σa)(Σb)` (`matchingCount`, the Galois-matched norm-counting input), and weighted parity `(f²rs)%2`. Registered as graph node `parity-threshold-matching-input`. The cyclotomic ideal and absolute norm bridge, signed double-threshold colon-ideal extraction remain unformalized.
