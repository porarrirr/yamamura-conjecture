# Exact common odd-valuation kernel by real relative parity matching

Refs #1 (scope comment 7549206854), #235/#253/#268/#301/#305/#310/#312/#337/#340/#341/#342/#345/#346/#348/#352/#356/#358–#367/#369/#370/#373/#376. Primary role: mathematical research. Candidate prose theorem, not universal completion. Credit #366 for real relative compression and ordinary matching ideals, #362/#369 for exact common-zero cross content, #340 for nonsplit compression, #373 for Smith layers. The distinct delta is an exact *parity* matching index after relative compression and its small-rank Smith description, not priority over support extraction or Smith theory.

## 1. Actual norms and parity ideals

Let q be an odd prime, n=q², L=lcm(1,...,n), A=L F_n=L(1+sum_{j=1}^n X^j/j). Write B(z+z^-1)=A(z)A(z^-1), K=Q(zeta_q+zeta_q^-1), E=Q(zeta_(q²)+zeta_(q²)^-1), m=(q-1)/2, G=Gal(K/Q). Use a=B(zeta_q+zeta_q^-1), beta=B(zeta_(q²)+zeta_(q²)^-1), c=N_(E/K)(beta). Exactly U=N_K(a), V=N_K(c)=N_E(beta) are the actual positive norms (as in #341/#366). They are q-units since A reduces modulo q to the nonzero monomial (L/q²) X^(q²). No change of constant or auxiliary norm.

For any nonzero integral element z in a number field, write O(z)=prod_P P^(v_P(z) mod 2), the squarefree ideal recording the odd local ideal valuations. This does not assert that the principal ideal has an element square root. Put A2=O(a), C2=O(c). For sigma in G define

    H_sigma=A2^sigma + C2, h_sigma=N(H_sigma),
    J2=prod_sigma h_sigma, M2=lcm_sigma h_sigma.

Here N of an ideal means its positive index in the ring of integers. Let sf denote the positive squarefree kernel of a positive integer. Then, without assuming UV square,

    sf(J2)=gcd(sf(U),sf(V)).                                  (1)

In particular if UV is square, its common kernel D equals sf(J2) exactly, even for D=1.

## 2. Proof and weighted lower bounds

At any rational prime p, let f be the common residue degree in K, and let the primes over p be indexed by the cyclic quotient of G by its decomposition group. Write a_i=v_P(a), c_i=v_P(c), eps_i=a_i mod 2, eta_i=c_i mod 2. Put t=#primes over p, A_p=sum_i eps_i, C_p=sum_i eta_i. Norm valuations give v_p(U)=f sum_i a_i, v_p(V)=f sum_i c_i.

For an induced cyclic shift j, ideal sums give v_p(h_sigma)=f sum_i eps_i eta_(i+j). At p unramified each shift occurs f times as sigma varies (at ramified p the multiplicity is ef; p=q is a unit of both norms and all indices). Each ordered pair occurs once among shifts j. Therefore for p!=q,

    v_p(J2)=f² A_p C_p.                                      (2)

Reduction modulo 2 proves (1); for p=q all valuations are zero. This proof includes even f: both original norm valuations and J2 valuation are even. In the common odd case the existing lift filter #253/#305 gives f=ord_q(p)=ord_(q²)(p) odd. Thus for every p|D, p^(f²)|J2 and p^f|M2. Indeed both A_p,C_p are odd, so an odd number of cyclic shifts have odd intersection. For f=1 this covers completely split primes with no additional hypothesis; for f>1 it covers nonsplit odd residue degrees. The squarefree kernel of J2 is exact, rather than just its radical.

## 3. Integration with existing actual indices

Let C_sigma=N((sigma(a),c)) and M=lcm_sigma C_sigma of #366. Because each local odd indicator product is at most the minimum of the original valuations, h_sigma|C_sigma and M2|M. Let H0 be the exact common-zero cross-content of #362/#369, prime to q, whose valuation is the sum of min(v_p(B(x)),v_p(B(y))) over all lower and upper real embeddings. Use a p-adic splitting field at p!=q with v(p)=1. The number of odd lower embedding valuations is f A_p, and the number of odd relative upper embedding valuations is f C_p. Each relative valuation is the sum of the q upper embedding valuations over that fiber, so the odd count in the relative field is at most the odd count of actual upper embedding valuations. The product of odd lower and odd upper embedding counts is at most H0's valuation since each odd/odd pair contributes at least one. Hence

    J2 | H0 | I0,   J2 | K_r,   M2 | M,

where I0 is the synchronized real/complex index (#356/#369) and K_r the stripped relative real index (#370), using their stated all-depth bounds. These last bridges rely on those prose candidates, not on a checked Lean dependency. The same proof gives J2|K_c using the complex pair sum, since for each real pair the four complex minima sum to at least the minimum of the two sums. For p of odd order f, the full-order #340 contents give the additional restriction D_f^(f²)|G_f^(f²); it is not asserted that J2 divides this bound, since even numbers of odd local places can still contribute to J2.

Thus a common kernel must equal sf(J2), with weighted divisibility as above, and lie in the previously established eligible support. This is a refinement of the *parity information* in H0 and M, not a proof of a universal upper bound. For example at abstract split profiles a=(1,2), c=(3,2), both norm valuations are odd while the ordinary all-cross minimum sum is 6 (even); J2 has valuation 1. At a=c=(2,0) the ordinary common support is nonempty but J2 is a unit. These are local algebra controls, not actual harmonic collisions. Replacing sf(J2) by sf(H0), or reducing the ordinary collision index modulo squares, is therefore unjustified in general.

## 4. Exact small-rank Smith computation

In the degree-m power integral basis of O_K=Z[zeta_q+zeta_q^-1], let s_i(a),s_i(c) be the positive Smith invariant factors of multiplication by the two actual real relative values. For p!=q the completed ring is a product of unramified degree-f integer rings. On each component multiplication by z is p^(v_P(z)) times an invertible Z_p-linear map; hence the corresponding Smith exponents repeat v_P(z) exactly f times. Both matrices are invertible modulo q. It follows that

    J2 = prod_(i,j) gcd(sf(s_i(a)), sf(s_j(c))).

Equivalently one can find the exponent at a prime p by computing the local Smith profiles of the two degree-m matrices and multiplying the counts of odd exponents. If using truncated local arithmetic, precision must strictly exceed all relevant Smith exponents; adaptively increase it, rather than assume squarefree or simple roots. Testing only primes dividing the ordinary matching M suffices for J2, since its support is contained there. This requires no full upper rational norm factorization, but does not avoid the need to identify candidate primes or determine local depths. It is not asserted to be faster than #235/#362. Credit #373 for Smith-layer collision indices in full cyclotomic fields; this formula extracts the exact common odd norm kernel, rather than the shared-depth tensor length.

The actual relative value c can be built via the cyclic product from #366: represent B by its n-vector in Z[X]/(X^n-1), multiply B(X^(1+kq)) for k=0,...,q-1, discard the equal nonmultiple-of-q coefficient fibers (their contribution vanishes at a primitive q²-root), and retain the coefficients at multiples of q. Symmetry yields the real representation via T_0=2, T_1=X, T_(j+1)=XT_j-T_(j-1). The checker compares both relative norm determinants to independent full resultants and verifies Smith determinant products.

## 5. What remains

No universal contradiction, no new solved degree, no D=1 exclusion. If sf(J2)=1, a hypothetical square requires both U and V individually square, but J2 being a unit (or square) does not itself rule this out. For D>1, #301's conditional conductor lower bound still needs a universal sufficiently small actual upper bound (and its stated RH/GRH hypotheses); none is proved here. Exact parity extraction alone does not discharge those obligations. Full patches of all cited PRs were not audited; latest metadata through #376 and selected prose notes #362/#366/#369/#370 read. Main STATUS and proof graph contain only the exploratory target; no route/Target/Result/graph/status/verifier changes.

Local standalone Python/SymPy 1.14.0 replay passed 69,904 profile pairs, 3,125 relative fiber profiles, exact actual q=3,5,7 relative norm/Smith checks (all gcd=1; already known degrees). Lean 4.36.0 now compiles `Yamamura.Research.RelativeParityMatching`: kernel-checked odd-product parity, odd-pair minimum inequalities, odd-fiber bounds, exact hard dimensions, and replay dimensions. Ideal odd-kernel/squarefree extraction, Galois shift ideal-sum norms, degree-Smith profiles, common-zero cross content, cyclic shift count, and actual relative norm/Smith bridges remain unformalized. Local verification: PASS Python/SymPy checker (69,904 profile pairs, 3,125 relative fiber profiles, exact q=3,5,7 relative norm/Smith checks); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. First remaining unresolved formal bridge is ideal norm/Smith profile decomposition and the cyclic shift count. Draft under AGENTS.md.

Replay:
    python3 Yamamura/Research/check_relative_parity_matching.py
    lake exe cache get
    lake env lean Yamamura/Research/RelativeParityMatching.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## Lean verification status

`Yamamura.Research.RelativeParityMatching` now compiles under Lean 4.36 and is kernel-checked: product parity `(a·b)%2=1 ↔ both odd`, odd-pair min bound, and odd-fiber sum bound. Registered as graph node `relative-parity-matching-input`. The ideal-norm and Smith profile bridge, exact squarefree kernel identity `sf(J2)=gcd(sf(U),sf(V))`, and decomposition counting remain unformalized.
