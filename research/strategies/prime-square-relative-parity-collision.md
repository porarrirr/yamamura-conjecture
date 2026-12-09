# Exact odd/odd collision parity under actual maximal-real relative descent

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7549172947)), #235/#253/#268/#340/#341/#345/#346/#348/#352/#356/#360/#362/#366/#369/#370; latest PR metadata through #372. Primary role: mathematical research. Candidate paper theorem, not a universal nonsquareness proof. Credit #362/#369 for the original real cross-minimum identity, #366 for same-field relative matching, #370 for power-difference indices. The incremental claim concerns odd valuations, not common support extraction or a new bound on the raw collision indices.

## 1. Actual data

Let q be an odd prime, n=q², L=lcm(1,...,n), A=L(1+sum_{j=1}^n X^j/j). Write K=Q(zeta_q)^+, E=Q(zeta_(q²))^+, [E:K]=q, m=[K:Q]=(q-1)/2, G=Gal(K/Q). Choose compatible primitive roots z=y^q. Define a=A(z)A(z^-1) in O_K, b=A(y)A(y^-1) in O_E, c=N_(E/K)(b) in O_K. Thus U=N_K(a), V=N_E(b)=N_K(c) are the actual positive integral norms. Nonvanishing also follows from F_n(w)=1+integral_0^1 (1-t^n)w/(1-tw) dt at nonidentity nth roots: the imaginary part has the sign of Im(w), which is nonzero for these odd-order roots. Positivity follows by conjugate pairing. At q, A mod q is (L/q²) X^(q²), since q² is the unique denominator with q-valuation 2; hence a,b,c and their norms are q-units.

For a nonzero integral ideal I of a number field, define odd(I)=product of prime ideals P with v_P(I) odd. This is the squarefree ideal representative of its ideal squareclass. For a positive integer N write sf(N)=product of rational primes with odd valuation. Define
    A2=odd((a)), B2=odd((b)), C2=odd((c)).
These are not the radicals of the ideals. No assertion about principality of these ideals is needed.

For sigma in G, put
    W_sigma=N_K(sigma(A2)+C2),
    W=prod_sigma W_sigma.
Choose any extension sigma~ in Gal(E/Q), and set
    W0=prod_sigma N_E(sigma~(A2 O_E)+B2).
The extension choice is immaterial because A2 O_E is extended from K. These are positive integers, all q-units. Define also the original real all-cross-minimum index
    H0=prod_sigma N_E((sigma(a),b)).
Here sigma(a) is viewed in E. This is exactly the prime-to-q common-zero index in #362/#369 (it is already a q-unit).

## 2. Theorem (unconditional parity descent and exact common odd kernel)

For every odd prime q, without a splitting restriction or a squareness hypothesis,
    W | W0 | H0,
    W0/W is an integer square,
    sf(W)=sf(W0)=gcd(sf(U),sf(V)).                     (1)
In addition W_sigma divides the original matching index C_sigma=N_K((sigma(a),c)) in #366, so W divides their product. In particular W0 and W divide both the synchronized collision index of #369 and the normalized real relative cross index K_r of #370 (where the latter is defined, q>=5), by the all-depth inequalities of those candidate paper proofs. The parity theorem itself does not depend on those PRs.

Proof. Fix any rational prime p!=q and a splitting completion with v(p)=1. Both cyclotomic fields are unramified at p, so all values of algebraic integers in their embeddings have integral valuations. For each embedding i of K let a_i=v(i(a)), c_i=v(i(c)), and for each embedding j of E let b_j=v(j(b)). The fibers of restriction E -> K have exactly q embeddings each; by the relative norm,
    c_i=sum_{j|i} b_j.
Put
    A_p=sum_i (a_i mod 2), B_p=sum_j (b_j mod 2),
    C_p=sum_i (c_i mod 2).
Ideal norms are sums of the prime ideal valuations over embeddings with residue-degree multiplicities. The ideal sum of two squarefree ideals has local exponent (a_i mod 2)(c_i mod 2). For fixed i, the embeddings i sigma run exactly once over all embeddings of K as sigma runs through G. Consequently
    v_p(W)=A_p C_p,
    v_p(W0)=A_p B_p,
    v_p(H0)=sum_{i,j} min(a_i,b_j).                    (2)
The last two equalities follow by fixing the upper embedding j and running over G; no independence or complete splitting is assumed.

In each fiber the count t_i=sum_{j|i}(b_j mod 2) is congruent to c_i modulo 2 and t_i >= c_i mod 2. Thus B_p-C_p is an even nonnegative integer. The first two formulas give v_p(W0)-v_p(W)=A_p(B_p-C_p) in 2 Z_{>=0}. Also (a_i mod 2)(b_j mod 2) <= min(a_i,b_j), proving W0|H0. At p=q all exponents are zero. This proves the divisibilities and square quotient in (1).

Since v_p(U)=sum_i a_i and v_p(V)=sum_j b_j=sum_i c_i, the reductions of A_p,B_p,C_p modulo 2 equal the corresponding norm valuation parities. Therefore
    v_p(W) mod 2 = (v_p(U) mod 2)(v_p(V) mod 2).
This is exactly the intersection of the rational odd supports, proving (1). The matching comparison follows from odd((a)) containing (a) as an ideal and odd((c)) containing (c); ideal sum reverses norm divisibility in the required direction. QED.

## 3. Split and nonsplit cases; exact private parity

If f is the residue degree of p in K, write o_a,o_c for the number of primes over p where a,c respectively have odd ideal valuation. Then
    v_p(W)=f² o_a o_c.
In particular even f cannot contribute to sf(W). At a common odd prime f,o_a,o_c are all odd, so p^(f²)|W, not just p^f|M for the lcm in #366. This is consistent with the earlier f² lower bound on H0, not a priority claim on that bound. Under UV square and the upper lift filter #253/#305, the common odd support splits into f=ord_q(p)=ord_(q²)(p)=1 and odd f>1. The latter also satisfies the coefficient-content constraints of #340. Formula (2) applies to the former as well without relying on content compression. There is no new exclusion of either sector here.

Let C=gcd(sf(U),sf(V)). Then (1) implies
    sf(U W)=sf(U)/C,   sf(V W)=sf(V)/C,
    gcd(sf(U W),sf(V W))=1,
    sf(UV)=sf(U W) sf(V W).
Thus UV square iff both UW and VW are squares, without the additional assumption that their shared-support portions are squarefree or that all root valuations are simple. This separates private odd parity (including mismatched parity at a shared rational prime) from raw shared support. This is an exact parity decomposition, not a guarantee of a witness. If W is square, UV square iff both U,V are squares. In particular proving W=1 alone does not rule out D=1.

The relative descent can strictly reduce the parity index before taking its squareclass: with a single lower valuation 1 and three upper valuations 1,1,1 in its fiber, W0 has exponent 3 while W has exponent 1. This is a synthetic valuation control, NOT an actual harmonic example. The integral square quotient is a general theorem, not a statistical observation.

## 4. Limits and reproducibility

The new invariant requires extracting odd prime-ideal valuations (or an equivalent exact arithmetic operation); no polynomial-time algorithm without factoring, uniform bound at the required O(q) scale, or new solved degree is claimed. It is weaker than a universal contradiction: neither #366's matching nor #369/#370's bounds force C=1 or force either private odd kernel to be nontrivial. A bound on W may be more targeted than a bound on all collisions, but none is proved here. Even if all common odd primes are eliminated, D=1 must be excluded separately. No use of RH/GRH in (1). No change to fixed Target, Result, graph, route, STATUS, verifier, toolchain or workflow. The proof graph on main is still in exploration with only target open.

Reviewed #340/#341/#345/#346/#348/#352 PR descriptions, later metadata through #372, and the full relevant prose of #362/#366/#369/#370; not a full patch audit of all requested PRs. Main has no selected route. Python/SymPy standalone local replay PASS: 65,536 finite valuation arrays, two strict synthetic controls (one with orbit repetitions of degree 3), five exact actual norm pairs q=3,5,7,11,13 (gcd 1), and four known actual split-prime rows. These are checks, not proof or new finite coverage. Initial exploratory exact q=17 resultant exceeded 10s timeout and is not claimed as passed. The committed checker is transcribed from executed local code. Lean/lake/elan unavailable; git DNS resolution failed. Clean checkout, Lean/Mathlib 4.36.0, cache, repository tests and verifier NOT RUN. Standalone Lean candidate covers only elementary odd-count and weighted fiber parity lemmas. Draft under AGENTS.md.

First formal goal: compile the elementary lemmas, then formalize odd ideal parts, ideal norm embedding sums, relative norm fiber equality and ideal-sum valuation formula. First remaining mathematical goal: produce an actual uniform witness against either of the two private odd kernels, or a sufficiently strong upper bound on W coupled to an unconditional lower bound; separately prove that U and V cannot both be squares. The present theorem does not close these goals.

Replay:
    python3 Yamamura/Research/check_prime_square_relative_parity.py
    lake exe cache get
    lake env lean Yamamura/Research/PrimeSquareRelativeParity.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py
