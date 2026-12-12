# Orbitwise real cubic cross pencils: exact common-support content

Refs #1 (target/exploration, scope comment 7548416910), #235/#253/#301/#305/#307/#308/#311/#312/#318/#322/#325/#328/#337/#339/#340/#341/#345/#346/#348/#352. Primary role: mathematical research. This is a candidate reduction, not a full proof. Credit #340 for coefficient-content extraction, #341 for real-product monotonicity and cubic integrality, #235 for the earlier exact complementary-support algorithm. The delta is an orbitwise polynomial-content refinement of the real/complex intersection, with no residue-degree restriction.

## 1. Actual factors and integral pencils

Let q be an odd prime, n=q², L=lcm(1,...,n), A=L(1+sum_{j=1}^n X^j/j).
Use the actual real polynomial B(z+z^-1)=A(z)A(z^-1) from #341.
Put K=Q(zeta_(q²)+zeta_(q²)^-1), y=zeta_(q²)+zeta_(q²)^-1.
Write T_k(z+z^-1)=z^k+z^-k (T_0=2,T_1=X,T_(k+1)=XT_k-T_(k-1)).
For a=1,...,(q-1)/2 put x_a=T_(qa)(y), beta=B(y), alpha_a=B(x_a).

The actual positive integer norms are U=N_(K_q^+/Q)(alpha_a) and V=N_(K/Q)(beta).
Here N_(K/Q)(alpha_a)=U^q. These are the full original complex norms, not auxiliary values.

Define c_a=(alpha_a-beta)/(x_a-y)^3, and P_a(t)=N_(K/Q)(c_a+t beta), where the norm is the product over all embeddings, taken in K[t]. The nonzero integral c_a is exactly the cubic divided difference in #341: the harmonic derivative vanishes at both roots, its Taylor expansion gives 2c_a integral, and at 2 the distinct odd-order real coordinates have unit difference. Strict real monotonicity gives c_a>0 at each embedding. Thus P_a belongs to Z[t], has nonzero constant and leading coefficient, and its degree is q(q-1)/2. Set C_a=positive gcd of all coefficients of P_a and C=product_a C_a.

Every ordered pair of lower and upper real roots occurs exactly once in the orbit list (a,sigma): fixing the upper real root indexed by b modulo sign, multiplication by b mod q permutes the lower real roots indexed by a modulo sign. Hence the product of the constant coefficients P_a(0) is precisely the real cubic index J+ of #341. The separate orbit norms are smaller-degree polynomials than the full cross pencil.

## 2. Exact p-adic content identity (including complete splitting)

For a prime p != q, work in an unramified splitting extension of Q_p containing the q²-th roots; normalize v(p)=1. Every real cross-root difference is a p-unit (distinct prime-to-p roots remain distinct modulo p, including in characteristic 2). For each conjugate pair x,y,
    min(v((B(x)-B(y))/(x-y)^3),v(B(y)))
      = min(v(B(x)),v(B(y))).
Indeed min(v(A-B),v(B))=min(v(A),v(B)) in any nonarchimedean valued field.

Gauss content multiplicativity over a discrete valuation ring: for nonzero polynomials, divide each by a uniformizer power making it primitive. Their reductions are nonzero in the residue-field polynomial ring, whose product is nonzero. Thus the minimum coefficient valuation of the product equals the sum of the minima of its factors. Applying this to the linear factors of P_a gives
    v_p(C_a)=sum_sigma min(v(B(sigma x_a)),v(B(sigma y))).
Summing over a yields the exact formula
    v_p(C)=sum_{x lower,y upper} min(v(B(x)),v(B(y))).       (1)
The integer coefficient gcd has exactly the minimum valuation in this unramified extension.

At p=q, A mod q is (L/q²) X^(q²), with unit coefficient, so U,V are q-units. The leading coefficient of every P_a is V, hence C is a q-unit. Formula (1) is needed only for p != q. In particular:
* rad(C)=rad(gcd(U,V)) exactly, with no bound on p and no Frobenius assumption.
* C divides J+, and each C_a divides gcd(U^q,V): the two bounds follow by summing the separate alpha and beta valuations over embeddings, using the formula above and the q-unit statement.
* Every prime in the removed band-one product M_n of #341 is a unit in U,V, so C also divides J+/M_n^N, N=phi(q)phi(q²)/4.
* Under the upper lift filter of #253/#305/#312, if p has common odd valuation then f=ord_q(p)=ord_(q²)(p) is odd. Frobenius orbit sizes on both real layers equal f. Grouping (1) by these orbits gives
    v_p(C)=f² sum_{i,j} min(a_i,b_j)
           >= f min(v_p(U),v_p(V)).
Here a_i,b_j are nonnegative integer root valuations on orbits, and sum min(a_i,b_j)>=min(sum a_i,sum b_j), by twice applying min(a,b)+min(a,c)>=min(a,b+c).
Consequently if UV is square and its two kernels equal D, then
    product_{p|D} p^ord_q(p) | C.
This applies to the fully split sector f=1 as well as the odd nonsplit sector from #340. In #301's conditional nontrivial-kernel mass argument, log C (or the log of its above-degree support, weighted appropriately) is a rigorous upper bound. No sufficiently small uniform estimate is proved.

This is not a novelty claim for exact common support by any method: #235 already computes it by complementary modular gcd. The new formula is a same-pair content of a cubic index pencil, with exact minimum valuation multiplicities, and a strict refinement of the simultaneous complex/real index support filter from #341.

## 3. Strict simultaneous-index false-positive exclusion

For p>n, completely split, calculate actual F(z) by modular Horner evaluation, and B by reciprocal product (scaling by L² is a unit). At q=29,p=33641, primitive q²-root 9880 mod p, #341 reports one complex cross equality and one real cross equality. The independent checker reproduces both counts and finds no real zero-pair; every orbit pencil is nonzero mod p. Therefore p does not divide C although p divides both cross indices. This strictly improves the intersection filter at the actual constant 1. It is a false-positive exclusion, not an odd/odd collision or new solved degree.

For an orbit, if exactly k of its constant factors c_a reduce to zero, and no actual common pair occurs, the t^k coefficient of P_a is a unit: it is the product of beta on those k factors and c_a on all others. All lower coefficients vanish mod p. If a true common pair occurs, the whole polynomial vanishes mod p. This supplies a low-coefficient test for isolated collisions, rather than evaluating the entire upper norm. It does not bound how many primes need to be checked.

## 4. Repeated valuations: a further exact reduction

For positive integers r,s, use the *unnormalized* orbit pencil
    P_a^(r,s)(t)=N_(K/Q)(alpha_a^r-beta^s+t beta^s),
    C(r,s)=product_a content(P_a^(r,s)).
The same argument now gives at every p!=q
    v_p(C(r,s))=sum_{x,y} min(r v(B(x)),s v(B(y))).
The q-unit assertion holds from leading coefficients V^s. Let u_p be the number of lower real roots with positive valuation, w_p the corresponding upper count. Both can be obtained as degrees of gcd(phi_d^+,B) mod p, since the real cyclotomic polynomials are separable at p!=q. If p|C, both counts are positive.
Choose r>=max_y v(B(y)) (or the explicit larger bound ceil(log(V)/log(p))). Then
    v_p(C(r,1))=u_p v_p(V).
Similarly, for s>=max_x v(B(x)),
    v_p(C(1,s))=w_p v_p(U).
Hence the entire common-sector parity is recovered exactly from content and root counts, including arbitrary repeated valuations and split roots. No bound on computational cost or claim of superiority to direct resultants is made. The private sector, D=1, and universal nonzero parity remain open. In particular C=1 only proves that shared cancellation is impossible; it does not prove either norm individually nonsquare.

## 5. Verification and handoff

Python 3 with SymPy 1.14.0: exact integer orbit pencils (cubic division in Q[y], integral coefficients, resultant and content) at q=3,5, and split finite-field actual controls (q,p)=(29,33641),(5,601),(7,491) passed locally. No common positive actual valuation is asserted in these controls. The checker compares the actual resultants and independently constructs finite-field linear products. Lean 4.36.0 now compiles `Yamamura.Research.PrimeSquareRealCrossPencil` with no `sorry`: kernel-checked linear pencil vanishing equivalence, exact q=29 hard prime-square dimensions, and replay dimensions. Orbitwise norm pencils, Gauss minimum-coefficient valuation multiplicativity, cubic integrality, powered pencils, finite-field root counting, exact shared support extraction, q-unit content, and actual resultant bridges remain unformalized. Local verification: PASS Python/SymPy checker (exact integer orbit pencils q=3,5 and finite-field controls q=29,p=33641, q=5,p=601, q=7,p=491); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully.

First formal goal: establish Gauss minimum-coefficient valuation multiplicativity and the norm polynomial's integral coefficients; then orbit enumeration and #341's cubic integrality. First remaining mathematical goal: obtain a pointwise small bound on the actual orbit contents or force a private odd valuation, and separately eliminate D=1. No change to Target/Result/route/graph/STATUS/verifier. No universal proof, no density or finite-coverage claim, no spectral optimization.

Replay:
    python3 Yamamura/Research/check_prime_square_real_cross_pencil.py
    lake exe cache get
    lake env lean Yamamura/Research/PrimeSquareRealCrossPencil.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## 6. Concurrent review through #361

After submission, #356–#361 were reviewed at PR-description level. Credit #356/#359 for independently aligning the real and complex cubic ideals on each inversion-class pair, and #358/#360/#361 for the same-pair trace/product identity. #356 independently excludes q=29,p=33641, so this control is no longer a novelty claim relative to the latest work. #353–#355 concern 11-adic bands; #357 gives a reciprocal-projective index.

The distinct delta of this pencil method is the **exact** shared-valuation sum, not merely an aligned lower bound. In the notation D=B(x)-B(y), E=trace(x)-trace(y), the aligned ideal is (D,B(x)E²) away from q. The pencil's pair ideal is (D,B(y))=(B(x),B(y)). The former ideal is contained in the latter, since B(x)E² belongs to (B(x),B(y)); normalization by cubic differences changes nothing away from q. Taking ideal norms orbitwise shows C divides the aligned index (prime-to-q). This removes the possible excess from equal nonzero trace/product pairs, even when both aligned indices vanish. The powered-pencil saturation formula also extracts both individual valuations on the shared sector rather than only bounding them. No example strictly separating the latest aligned index from C is asserted; no new degree coverage or uniform small-height bound is claimed.

## Lean verification status

`Yamamura.Research.PrimeSquareRealCrossPencil` now compiles under Lean 4.36 and is kernel-checked: the linear pencil vanishing criterion `(a − b) + t·b` vanishes exactly at the unique parameter `t` determined by the difference, the kernel input for orbitwise pencil root counts. Registered as graph node `real-cross-pencil-input`. Gauss minimum-coefficient valuation multiplicativity, orbit enumeration, cubic integrality, and exact valuation-sum extraction remain unformalized.
