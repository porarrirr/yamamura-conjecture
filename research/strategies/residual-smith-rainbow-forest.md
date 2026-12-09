# Rooted rainbow forests and large-prime budgets for actual residual norm squareclasses

Refs #1 (target/exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7550099645), #235/#253/#315/#323/#338/#342/#373/#376/#395/#396/#397. Main latest PR metadata checked through #400. Primary role: mathematical research. Credit #315 for valuation-matrix cut rank, #395 for prime-row even-clique sumsets, and #397 for exact block energies. The result below is a necessary condition on **each nonzero minor**, with distinct prime labels, specified roots and factorization-free integer lcm budgets after removing small primes. It is not claimed to be stronger than the full feasible prime-row sumset test of #395 with all exact data, nor a universal proof.

## Actual data and removal of small primes

Fix odd n=s²>1, L=lcm(1,...,n), A=L F_n, and D={d>1:d|n}. The actual positive integers R_d=Res(Phi_d,A) are the norms used throughout. Nonvanishing follows from the harmonic integral bound in #396 (or mod-2 monomial reduction). F_n'=G_n, the geometric sum of length n. Since n=1 mod 8 and n is square, [disc(F_n)]=[prod_d R_d] over Q: the other factors are n and L^(-(n-1)), both squares.

Fix an arbitrary partition D=B_1 disjoint union ... disjoint union B_t. Put P_i=prod_(d in B_i) R_d. Choose E_i=P_i, or use the exact positive integer E_(B_i) of #397, which has the identical rational squareclass. For an integer X>=2 put strip_X(a)=a/prod_(p<=X)p^v_p(a), U_i=strip_X(E_i). All U_i are positive and supported only at primes >X. Thus [prod U_i] is the >X part of the actual discriminant squareclass. In particular, nonsquareness of prod U_i proves the existence of a prime p>X with odd actual discriminant valuation, whether or not there was also a small unit witness. Set X=n for the requested above-degree selector.

For i!=j define the exact upper support integers
    G_ij = gcd(U_i,U_j, strip_X(prod_(d in B_i,e in B_j) Z_de)),
where Z_de=|C_d tensor_Z C_e| and C_d=Z[zeta_d]/(A(zeta_d)), as in #397. One may instead omit the third gcd argument or use any proven upper support multiple. If p occurs oddly in both U_i and U_j, it occurs oddly in some actual R_d and R_e from the respective blocks, hence divides Z_de by the finite abelian p-primary tensor identity. In particular p|G_ij. No replacement of actual norms by auxiliary seeds is made.

Choose k odd primes ell<=X (or any finite set of quadratic characters unramified on the residual U_i). Define the signature matrix H over F2 by (-1)^H_(a,i)=(U_i/ell_a), the Legendre symbol. This matrix can be computed using the exact local unit character of P_i and the small-prime valuation parities:
    (U_i/ell) = chi_ell(P_i/ell^v_ell(P_i))
                 * prod_(p<=X,p!=ell) (p/ell)^v_p(P_i)
Here chi_ell is the quadratic character of the normalized ell-adic unit. This is independent of the choice of E_i since their squareclasses agree. #396/#391 give the local inputs (including conductor-specific tame and wild contributions); no bound on singular depths is required. For a large prime p let lambda(p) be the vector of its quadratic characters at the selected ell's, encoded in F2.

## Theorem: minor-specific rooted rainbow forest

Suppose prod_i U_i is a square. Let I be any set of r character rows and J any set of r block columns for which det H[I,J]=1. There exist r distinct primes p_1,...,p_r > X and r edges (i_h,j_h) on the t block vertices with all of the following simultaneously:

1. p_h divides G_(i_h,j_h); both endpoints actually have odd p_h-valuation in their residual block squareclass.
2. The r vectors lambda(p_h) restricted to I are linearly independent.
3. The edges form a forest, with exactly one vertex of the complement of J in each component (including isolated vertices). In particular each vertex of J has a path to a root in the complement, and there are exactly r distinct edges.
4. For every subset T of these edges, prod_(h in T) p_h divides lcm_(h in T) G_(i_h,j_h). Consequently this lcm is at least Q_|T|(X), where Q_j(X) is the product of the j smallest primes >X (Q_0=1). For every subset K of J, the lcm of all G_ij with an endpoint in K is at least Q_|K|(X).

Proof. Let x_p=(v_p(U_i) mod 2)_i for the finite set of primes dividing some U_i. The square assumption says every x_p has even weight. Unique factorization gives H=sum_p lambda(p) x_p^T. Apply Cauchy–Binet to the chosen r-by-r minor, using the matrices of restricted lambda and x rows. Since the determinant is 1 in F2, at least one r-element prime subset has both determinants equal to 1. In particular the p's are distinct and their restricted character vectors independent. Every even x_p is a sum of vectors e_i+e_j with disjoint pairs of endpoints in its actual support (pair the support arbitrarily). Multilinearity of the second determinant selects one edge per p such that the edge incidence vectors restricted to J still have determinant 1. Each selected edge therefore has the actual support asserted in (1). The full edge incidence vectors are independent, so there are no repetitions or cycles (a cycle sums to zero). For each tree component with v vertices and v-1 edges, the restricted incidence matrix separates as a block with v-1 rows and |J intersect component| columns. Since the full square matrix is invertible, each block must have equal row and column counts, including isolated vertices. Thus exactly one vertex in each component lies outside J. This proves (3), without a graph-packing assumption.

For (4), each distinct selected prime divides its edge integer and hence the lcm; their product divides it. Orient each tree toward its unique root. Each vertex of K has exactly one outgoing edge to its parent, and those |K| edges are distinct. The corresponding primes are distinct and divide the lcm of all edge integers incident to K. The prime-product lower bound follows. QED.

## Consequences: an above-degree witness without choosing a prime in advance

For any nonzero minor H[I,J], enumerate rooted forests of the specified shape on edges with G_ij>1. If none has the simultaneous lcm lower bounds in (4), then the actual residual discriminant squareclass is nonsquare. Even cheaper: a single subset K of J with

    lcm_(i in K, j!=i) G_ij < Q_|K|(X)

proves there is a prime p>X of odd discriminant valuation. No prime factorization of the G's is needed for these sufficient obstructions. A sharper (factored) test retains the distinctness and independence of prime characters on I. For singleton partition, each selected prime also satisfies the residue-degree divisibility v_p(Z_de)>=f_d f_e of #373; the weighted version can be imposed on edge choices. For X=n, these are all unramified primes, so the exact f_d=ord_d(p) is available.

This is a new use of the residual factorwise local unit data: the total local unit character may be positive at every selected prime, yet a nonzero minor still forces a supply of distinct large collision primes with particular roots and character vectors under the square hypothesis. Rank alone, or the total Smith-layer parity, does not give the rooted forest and subset lcm bounds. Full #395 row-sumset feasibility implies the forest constraints, but can require factoring all collision indices and enumerating entire prime rows. Here any sufficiently small actual upper support integers suffice.

## Actual control (not new degree coverage)

Hard square n=49=7²; partition {7},{49}; X=n; choose ell=11. Exact integer resultants independently give R_7 and R_49 of 427 and 2998 bits, neither divisible by any prime <=49. Their Legendre signs at 11 are both -1, so the full sign is +1 and 11 is not a witness. Yet gcd(R_7,R_49)=1, H=[1 1], and taking J={7} gives the impossible inequality 1>=53. Thus the theorem proves a prime p>49 with odd full discriminant valuation using a locally square test prime and actual common-factor arithmetic. The checker also independently computes the entire critical resultant and compares it to the factor product. The large prime 88725463 is separately confirmed to have v_p(R_7)=1 and v_p(R_49)=0. This is a control of the new criterion, not a new solved degree; n=49 was already known (#235/#248). The rank-one instance here also follows from #235. No new degree beyond prior coverage is claimed.

250 deterministic even-row signature examples independently check the Cauchy–Binet/edge-selection conclusion; these are algebra controls only, not substitutes for harmonic data. Python 3.13.5/SymPy 1.14.0: standalone checker passed, and it was made compatible with Python 3.9 by replacing `int.bit_count` with an equivalent count. A full exact resultant attempt for n=441 hit the 20-second local command timeout; partial output through d=147 is not used as evidence. Lean 4.36.0 now contains `Yamamura.Research.ResidualSmithRainbowForest`: kernel-reduced exact factorization and modular certificates that `88725463` divides the conductor-7 resultant exactly once and is absent from the conductor-49 resultant, both probe-11 nonresidue values, and the singleton budget inequality/endgame. Cauchy–Binet for the binary signature factorization, determinant multilinearity, the rooted incidence lemma, actual resultant construction, and primality proof remain unformalized. PASS checker (250 algebra controls and exact actual control); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). No formal graph promotion requested. First remaining formal goal: Cauchy–Binet for the binary signature factorization, then determinant multilinearity and the rooted incidence lemma; next commands:
    python3 Yamamura/Research/check_residual_smith_forest.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## Remaining mathematical obligation

For arbitrary hard n, it is still necessary to prove that some residual nonzero minor violates an actual large-prime collision budget, or find an independent witness. In particular rank zero (all tested residual signatures zero) is not excluded, and the actual overlap bounds may be enormous even when a nonzero minor exists. #323/#338/#342 preclude naive fixed-pool strategies. Neither Cauchy–Binet, maximum-cut compression, nor the known local formulas imply the existence of a nonzero minor or a budget violation for every n. No GRH, full proof, or new degree coverage claim. Fixed Target, Result, graph, STATUS, route, workflow and verifier untouched.

## Lean verification status

`Yamamura.Research.ResidualSmithRainbowForest` now compiles under Lean 4.36 and is kernel-checked: the exact n=49 resultant factorization certificate — prime 88725463 divides `resultant7N49` exactly once (nonzero residue mod p²) and is absent from `resultant49N49`, the actual nonresidue Euler controls at 11, and the singleton lcm budget obstruction. Registered as graph node `residual-smith-forest-input`. Binary minor Cauchy–Binet, multilinearity, and the rooted incidence lemma remain unformalized.
