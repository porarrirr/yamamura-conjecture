# Exact collision content of the actual harmonic critical values

Refs #1 (target/exploration; [scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7542488728)), #231/#234/#235/#238/#239/#247/#251/#253/#254/#255/#256, concurrent #260/#262/#264. Primary role: mathematical research.

**Scope narrowing:** #262 appeared during this investigation and independently gives the critical-value order index / ordinary cross-resultant obstruction. Credit that PR for the index, divided differences, and its cut bound. The distinct delta here is the **coefficient content of the indeterminate-scaled cross-resultant**, an exact valuation identity (including ramification and split primes), global cancellation divisibility, and an actual counterexample to replacing coefficient content by even *all* integer specializations. This is not a proof of Yamamura or an improvement in finite coverage.

## 1. Actual norms and the global collision polynomial

Let n=s²>1 be odd, L=lcm(1,...,n), G=L(1+sum_{k=1}^n X^k/k), H=(X^n-1)/(X-1). For a nonempty set S of conductors d>1 dividing n put H_S=prod Phi_d, Z_S its roots in an algebraic closure, m_S=deg H_S, N_S=prod_{z in Z_S}G(z)=prod_{d in S}R_d. In characteristic zero all the G(z) are nonzero: G mod 2 is the single monomial X^(2^floor(log2 n)), and H mod 2 is separable with nonzero roots. Conjugate pairing gives positive N_S; the same monomial reduction gives odd N_S. For square n, disc(F_n)=n L^(1-n) N_all, so its squareclass is that of the positive N_all.

For disjoint nonempty S,T define the following polynomial and positive integer:
 
    C_ST(U) = prod_{z in Z_S, w in Z_T} (G(z)-U G(w)),
    c_ST = gcd of all integer coefficients of C_ST(U), taken positive.

The polynomial has integer coefficients: its coefficients are algebraic integers invariant under every automorphism of the splitting field. Its degree is m_S*m_T, leading coefficient up to sign N_T^m_S and constant N_S^m_T, both nonzero. The content is odd by reduction of those coefficients at 2. It is a mixed resultant of actual critical-value characteristic polynomials, not of auxiliary exponential seeds. Namely, C_S(Y)=det(Y-M_G on Z[X]/H_S); C_ST(U)=Res_Y(C_S(Y), U^m_T C_T(Y/U)), since the second polynomial has roots U G(w).

At U=1 this is the ordinary cross-resultant of #262, which may have false positives from two equal NONZERO critical values modulo p. The whole coefficient vector eliminates these.

## 2. Exact all-depth identity

For every rational prime p, choose an embedding into an algebraic closure of Q_p and extend v with v(p)=1. Put a_z=v(G(z)), b_w=v(G(w)). These are nonnegative rational numbers, not necessarily integers if p divides n. Then

    v_p(c_ST) = sum_{z,w} min(a_z,b_w).                      (1)

Proof: choose one finite extension E/Q_p splitting H. With its integer-valued uniformizer valuation, the minimum coefficient valuation of a product of nonzero polynomials is the sum of the individual minima. Indeed, divide each polynomial by its minimum uniformizer power and reduce the resulting primitive polynomials in the residue field; their product is nonzero because the residue field is a domain. Apply this to the linear polynomials G(z)-UG(w) and divide by the ramification index. The minimum of the valuations of the rational integer coefficients is exactly v_p(c_ST). The formula does not need simple roots modulo p, unit denominators, residue degree bounds, or distinct reductions of roots.

In particular:

    p|c_ST  iff  p|N_S and p|N_T.                         (2)
    gcd(N_S,N_T) | c_ST | gcd(N_S^m_T,N_T^m_S).            (3)

For the lower bound in (3), use sum_j min(a,b_j) >= min(a,sum_j b_j), then sum_i min(a_i,sum_j b_j) >= min(sum_i a_i,sum_j b_j). The upper bound follows from either min(a,b)<=a or <=b (also from constant/leading coefficients). At an unramified prime, (1) equals sum_{h>=1} number of roots of S of valuation >=h times the number of roots of T of valuation >=h. At a ramified prime the corresponding sum over integer uniformizer depths is divided by e(E/Q_p).

Thus c_ST is an integer reservoir of actual pairwise collisions with their depth weights, not an over-approximation of allowed Frobenius orbits. In particular (1) includes completely split primes. Equation (2) overlaps the support detected by #235/#239; (1), unlike a support test, is exact at all depths. Neither is claimed to be computationally superior to those procedures.

## 3. Global consequences with cancellation allowed

Write sf(M)=prod_{p: v_p(M) odd}p for a positive integer M.

**Cut obstruction.** Under the square-discriminant hypothesis, sf(N_S)=sf(N_T) for every complementary pair of nonempty blocks. Hence sf(N_S)|c_ST by (3). More generally sf(N_S) not dividing c_ST suffices for nonsquareness, irrespective of whether many factors in either block share odd valuations.

For any integer j, c_ST divides C_ST(j). Therefore a sufficient certificate, without computing the complementary norm as an integer, is that the part of N_S supported outside gcd(N_S,C_ST(j_1),...,C_ST(j_r)) is nonsquare. To obtain this part, start with M=N_S and repeatedly divide M by gcd(M,g) until the gcd is 1, with g the stated gcd. The proof uses (2); every prime common to the two blocks divides every specialization, so the remaining valuations cannot cancel across the cut. False positives can only weaken this certificate.

**Global weighted budget.** For any partition into nonempty conductor blocks S_i, put K=prod_i sf(N_{S_i}) and B=prod_{i<j}c_{S_i,S_j}. At a prime p let k_p be the number of blocks with odd valuation. By (3), v_p(B)>=binom(k_p,2); more precisely v_p(B)>=sum_{i<j} min(v_p(N_{S_i}),v_p(N_{S_j})). In particular

    K / sf(N_all) | B²,
    sf(N_all) >= K / gcd(K,B²).

If N_all is square then K|B² and every k_p is even. These are simultaneous global divisibility/size constraints on the *actual* norms. They do not assume independent supports and hold also at primes dividing n. A violation for any partition certifies the true discriminant. Conversely we do NOT assert that these necessary conditions suffice for squareness, nor that their violation is guaranteed. The current crude height bounds on B are too large to establish a universal violation.

For pure prime-power n=q^(2a), the q-leading band has digit 1 and G mod q is a nonzero monomial, so q divides no R_d; no degree-prime collision is possible. The cut and content identities still apply to arbitrary grouping of the 2a factors; a uniform induction step on a is not established. For mixed n the ramified formula (1) already handles degree primes.

## 4. Why neither the ordinary cross-index nor all scalar evaluations are exact

#262's divided-difference integer J(S,T) is given by |C_ST(1)|/|Res(H_S,H_T)|. The quotient is integral since each (G(z)-G(w))/(z-w) is integral and the product is rational; it is odd since G mod 2 permutes the roots via a power of Frobenius, making all numerator and denominator differences units at 2. This is credited to #262. Its ordinary index counts equality at nonzero values too. Unlike that index, (1) counts exactly pairs of zeros with their depths.

Let D=m_S*m_T and let delta be the positive gcd of C_ST(j) over all integers j (equivalently j=0,...,D). Then

    c_ST | delta | D! c_ST.                               (4)

To see the second divisibility, write C_ST/c_ST in the binomial polynomial basis by finite differences at 0. The gcd of its integer values divides all the finite differences; multiplying the binomial expansion by D! yields integral monomial coefficients all divisible by that gcd. Primitivity of C_ST/c_ST then gives the bound. This proves equality of p-valuations for p>D but not for small primes. The assertion that all integer evaluations determine the content at every split prime is false even for actual hard-quarter norms.

**Actual counterexample:** n=441=21², p=883>n, w=-2 mod p of exact order n. For each j=1,...,440 compute a_j=G(w^j) mod p. #234 already establishes the unique zero j=404 of conductor 441 and its odd lifted valuation; that earlier witness is not a new result here. Let A be the set of a_j with exact conductor 441 and B the set with exact conductor 49. Every member of B is nonzero. The exact ratio set {a/b : a in A, b in B} is all of F_883 (verified by modular Horner and finite enumeration). Consequently

    C_{441,49}(u)=0 mod 883 for every integer u,
    C_{441,49}(U) != 0 as a polynomial in F_883[U],
    v_883(c_{441,49})=0.

In fact its degree is 252*42=10584, and its leading coefficient is nonzero, since the entire conductor-49 block is a unit. Thus U^883-U divides the nonzero polynomial modulo 883. This is a genuine, completely split, harmonic-value false positive for **every** scalar evaluation, not just U=1. Using conductor 3 instead gives intersection of the two value sets {587} at U=1 but empty intersection at U=3. The coefficient-content distinction is essential; it cannot be obtained by repeatedly changing a scalar integer and assuming eventual success at every p. This counterexample is not a local square or a counterexample to Yamamura.

## 5. Exact controls and handoff

Standalone Python 3.13.5 / SymPy 1.14.0 local checker PASS: 100 seeded split integer products, 500 individual valuation identities, two explicit synthetic controls, three exact actual harmonic cross-resultants and direct norm comparisons (n=25,49,81), and the split-prime n=441 ratio-set certificate. 6.60 s / 136624 KiB. For the three exact controls gcd(N_{d},C_ST(1))=1 and N_d is nonsquare, with bit lengths 138,427,232 respectively; n=25,49 overlap #262 and are credited there; n=81 is an outside-hard-quarter control, not new coverage. Lean 4.36.0 now contains `Yamamura.Research.CriticalValueCollisionContent`: kernel-reduced exact split-prime parameters, modular order certificates of `w=-2`, scalar-twist dimensions, conductor-three twist control, and replay dimensions.

First remaining mathematical goal: establish a uniform violation of the cut or weighted divisibility constraints (or another actual witness), using a bound on the coefficient content relative to the squarefree kernels, not merely the ordinary cross-index or local collision degree capacities. Nothing here proves such a bound. In particular #255's abstract model is not yet excluded uniformly and #256's genuine local-square examples remain valid.

The coefficient-content valuation theorem, DVR base change, integer mixed resultant, ratio-set enumeration, and squarefree-cut bridge remain unformalized. Local verification: PASS exact Python/SymPy checker (100 split-product controls, 500 valuation identities, three exact harmonic cross-resultants, split-prime ratio certificate); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). First remaining formal goal: content valuation multiplicativity in a discrete valuation ring and base change to a splitting field, then the integer mixed resultant and (1), then the squarefree cut bridge. Next commands:

    python3 Yamamura/Research/check_critical_value_collision_content.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

No changes to Target, Result, graph, route or verification infrastructure. Candidate status only; no formal/linked promotion.
