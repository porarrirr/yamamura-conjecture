# Polarized relative collision depth energy for actual prime squares

Refs #1 (target/exploration, scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7549235990), #268/#340/#341/#356/#359/#362/#366/#369/#370. Primary role: mathematical research. Candidate prose proof, not a solution. Credit #366 for same-field matching ideals and #268/#362 for exact minimum-valuation content; the distinct delta is polarization with self-pair ideals and exact squareclass equivalence, not support extraction.

## 1. Actual inputs

For odd prime q set n=q², L=lcm(1,...,n), A=L F_n, K=Q(zeta_q+zeta_q^-1), E=Q(zeta_(q²)+zeta_(q²)^-1), G=Gal(K/Q), m=(q-1)/2. Let a=A(zeta_q)A(zeta_q^-1) and c=N_(E/K)(A(zeta_(q²))A(zeta_(q²)^-1)). The actual positive integers U=N_K(a), V=N_K(c) are exactly the two original cyclotomic resultants (as in #366). No normalization changes their square classes. Their nonvanishing follows from the actual critical-value nonvanishing used in #341. Both are q-units: modulo q, A=(L/q²) X^(q²); every root of unity is a unit.

For nonzero integral b,d in K put J(b,d)=product_(sigma in G) N((b,sigma(d))), with N the absolute ideal norm. This is an integer, J(b,d)=J(d,b) by Galois invariance and sigma -> sigma^-1. Unlike #366's lcm, this is the product with multiplicity. Define

    H = J(a,a) J(c,c) / J(a,c)^2.

## 2. Exact depth energy theorem

H is a positive integer and H is a rational square iff UV is a rational square. Moreover, writing g=gcd(U,V),

    (UV/g²) | H,   H/(UV/g²) is an integer square.

For every rational p != q, let f be its residue degree in K, and put A_t=#{P|p : v_P(a)>=t}, C_t=#{P|p : v_P(c)>=t} for t>=1, with integral prime-ideal valuations. The new exact formula is

    v_p(H)= f² sum_(t>=1) (A_t-C_t)^2.

In particular the same formula applies to complete splitting (f=1) and nonsplit p, without a lift filter or oddness hypothesis. At q all terms are zero.

Proof. In a Dedekind domain the sum ideal has the minimum valuation. For p!=q the extension is unramified and each prime over p has stabilizer of order f. Each ordered pair P,Q occurs f times among (P,sigma^-1 P), and ideal norm contributes another f. Thus
    v_p(J(b,d))=f² sum_(P,Q|p) min(v_P(b),v_Q(d))
               =f² sum_(t>=1) B_t D_t.
The second equality expands each minimum as a sum of simultaneous threshold indicators. Polarize the three expressions to obtain the displayed depth energy. Nonnegativity proves integrality. Since integer x² == x mod 2, f² == f mod 2, its parity equals f sum_t(A_t+C_t)=v_p(UV). Also
    f² sum_t (A_t-C_t)^2 >= f |sum_t(A_t-C_t)| = |v_p(U)-v_p(V)|.
This gives the stated divisibility and even quotient valuation, at every p. At q all ideals are units. This proves all assertions without GRH or a bounded prime search.

Each self product satisfies J(a,a)=U X², J(c,c)=V Y² for positive integers X,Y: its valuation f² sum A_t² minus f sum A_t is nonnegative and even. Thus H is not merely a common-support upper bound; it is an exact alternative squareclass representative including private primes and unequal-depth collisions. H=1 iff the two multisets of ideal valuations agree at every rational prime. H>1 does NOT imply nonsquareness.

For any positive odd integer r replace a by a^r; the same energy gives the same square class, and H_r is computed by J(a,a)^r J(c,c)/J(a^r,c)^2. In particular r=q connects to the actual relative comparison in #370. The cross product J(a^q,c) divides the stripped real relative index K_r of #370: each ideal (a^q,sigma c) contains a^q-sigma c, so its norm divides the latter absolute norm, and q and all band-one primes are units in both a,c. Their product gives the divisibility. This is a candidate connection to #370's independently stated normalization, not a formal link. The self products do not have a sufficiently small proven height; no contradiction follows from this divisibility alone.

## 3. Odd-layer polarization and D=1

Let b_odd be the squarefree integral ideal formed from prime ideals with odd v_P(b). Define J_odd(b,d) by the same product of norms of sums but with these ideals instead of principal ideals. If k_a,k_c count the odd prime-ideal valuations at p, then away from q
    v_p(J_odd(a,c))=f² k_a k_c,
    v_p(J_odd(a,a))=f² k_a²,
    v_p(J_odd(c,c))=f² k_c².
Thus the squarefree kernel of J_odd(a,c) is exactly gcd(sf(U),sf(V)), and the polarized quotient has valuation (f(k_a-k_c))². The latter is always integral and is a fourth power iff UV is a square. Separately J_odd(a,a) is a fourth power iff U is a square, and similarly for V. These are exact, including D=1, but odd-layer ideal construction requires valuation parity, not a factorization-free improvement. In particular an exact fourth-power reformulation is NOT an exclusion of the D=1 case.

For the hypothetical common kernel D, every p|D has f=ord_q(p)=ord_(q²)(p) odd by the existing lift filter. Then p^(f²) divides J_odd(a,c) and J(a,c); this weighted lower bound is compatible with #359 and is not a novelty claim. Odd-layer self products distinguish primes where even positive valuations are the only source of apparent overlap. The #340 nonsplit content and #369 synchronized collision ideal can still be intersected with the weighted common support; no upper bound on that mass is proved here.

## 4. Exact integer computation

As in #366 use the actual cyclic coefficient product to compute a,c in the degree-m real cyclotomic integral basis. The columns of the two multiplication matrices give the sum ideal, and column HNF determinant gives the ideal norm. Form the m self and cross products and their exact quotient. This avoids factoring the actual rational norms in the depth-energy version, but not necessarily computing them or saving runtime versus the direct resultant. The checker independently compares the original full cyclotomic resultants. It also verifies 4096 bounded profile pairs and the synthetic (1,1,0) versus (0,0,2) example: equal total valuations but energy 2. This does not refute the target.

## 5. Status and next obligation

Local Python/SymPy exact checker passed (4096 profile pairs and actual q=3,5,7); those degrees are already known. Lean 4.36.0 now compiles `Yamamura.Research.RelativeCollisionEnergy`: kernel-checked polarization identity/nonnegativity, mod-2 energy parity, exact hard dimensions, and replay dimensions. Finite depth-layer expansion, Galois prime stabilizer counts, ideal norms, HNF lattice indices, self/cross ideal polarization, fourth-power squareclass extraction, and actual resultant bridges remain unformalized. Local verification: PASS Python/SymPy exact checker (4096 profile pairs plus actual q=3,5,7 resultant and HNF comparisons); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. First remaining formal goal: formalize finite depth-layer expansion and Galois prime stabilizer counts. Next mathematical goal: derive an actual non-square energy (e.g. a pointwise odd-depth-sum witness) for every hard q, or an unconditional sufficiently sharp upper bound on eligible common mass plus an independent D=1 exclusion. No such universal result is established. #301's O(q) lower bound uses additional analytic assumptions and D>1; it does not yield an unconditional proof here. #331/#334 growing local blind zones and #310/#312 spectral obstructions remain. No new finite degree coverage or changes to Target/Result/graph/route/STATUS/verifier. Latest PR metadata reviewed through #372, full notes of #362/#366/#370 and selected earlier descriptions; not every patch audited.

Replay:
    python3 Yamamura/Research/check_relative_collision_energy.py
    lake exe cache get
    lake env lean Yamamura/Research/RelativeCollisionEnergy.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## Lean verification status

`Yamamura.Research.RelativeCollisionEnergy` now compiles under Lean 4.36 and is kernel-checked: polarization `a²+b²−2ab=(a−b)²` with nonnegativity, and its mod-2 collapse `(a−b)²=a+b` in `ZMod 2`. Registered as graph node `relative-collision-energy-input`. Finite depth expansion, prime stabilizer count, ideal norms, and the exact squareclass energy theorem remain unformalized.
