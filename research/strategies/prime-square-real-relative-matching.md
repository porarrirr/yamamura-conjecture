# Real relative-norm matching ideals for actual prime-square cancellation

Refs #1 (target/exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7548412464), #235/#253/#262/#268/#275/#301/#305/#307/#308/#311/#312/#318/#322/#325/#328/#335/#337/#339/#340/#341/#345/#346/#348; latest PR metadata through #353. Primary role: mathematical research. Candidate, not a universal proof.

## 1. Actual relative compression

Let q be an odd prime, n=q^2, L=lcm(1,...,n), A=L(1+sum_{i=1}^n X^i/i). Set K=Q(zeta_q+zeta_q^-1), E=Q(zeta_(q^2)+zeta_(q^2)^-1), m=(q-1)/2, G=Gal(K/Q). For B(z+z^-1)=A(z)A(z^-1), define a=B(zeta_q+zeta_q^-1) and c=N_(E/K)(B(zeta_(q^2)+zeta_(q^2)^-1)). These are nonzero positive algebraic integers (#341), and exactly
    U=N_(K/Q)(a)=Res(Phi_q,A),
    V=N_(K/Q)(c)=Res(Phi_(q^2),A).
No auxiliary norm or variable constant is used. The extension E/K has degree q. Credit #337 for the complex relative norm and #341 for real critical products. Here the relative norm is computed before matching, so both values are in the same degree-m field.

## 2. Exact matching theorem

For each sigma in G form the nonzero integral ideal I_sigma=(sigma(a),c) of O_K, put C_sigma=[O_K:I_sigma] and M=lcm_sigma C_sigma. Then
    M | gcd(U,V),    rad(M)=rad(gcd(U,V)).
At every rational prime p let f be its residue degree in K, and set a_P=v_P(a), b_P=v_P(c) for primes P over p, normalized ideal valuations. Then
    v_p(C_sigma)=f sum_(P|p) min(a_(sigma^-1 P),b_P),
    v_p(M)=f max_sigma sum_(P|p) min(a_(sigma^-1 P),b_P).
Proof: in a Dedekind domain the sum of principal ideals has the minimum valuation. Absolute ideal norms give the first identity and lcm the second. Both norms of principal ideals are divisible by C_sigma, since I_sigma contains both principal ideals. Thus M divides both. If p divides both U and V, there are primes P,Q with a_P,b_Q positive; the Galois group acts transitively above p, so some sigma sends P to Q, yielding v_p(C_sigma)>=f. The converse follows from divisibility. This proof also works at ramified primes.

For an unramified p let k=m/f, the number of primes above p. The average over sigma of v_p(C_sigma) is (f/k) sum_(P,Q) min(a_P,b_Q), since for each pair the number of sigma sending P to Q is f. Thus
    v_p(M) >= ceil((f/k) sum_(P,Q) min(a_P,b_Q)).
If min(v_p(U),v_p(V))=f and both valuations are positive, then v_p(M)=f exactly. The max rather than the all-cross sum matters even at split primes: if the two valuation vectors are (1,1,0) and (0,0,2), the max matching depth is 1, while gcd depth is 2. The checker realizes this in the real seventh cyclotomic field at p=29. This synthetic illustration is not harmonic.

A scalar-polynomial version: let P_sigma(T)=N_(K/Q)(c+T sigma(a)). Its coefficient content equals C_sigma. Indeed in a splitting completion with v(p)=1 the Gauss valuation is multiplicative, and the content valuation is the sum of the minimum valuations of the two coefficients of each conjugate linear factor. Each prime ideal appears ef times among the embeddings, with normalized valuation divided by e, giving exactly the ideal formula. If p>m, C_sigma's p-valuation is also the minimum of the valuations of P_sigma(0),...,P_sigma(m), by the invertible Vandermonde matrix over Z_p. This removes the scalar-specialization obstruction of #268 for above-degree primes using degree m rather than the full cross-pair degree. It is not necessary to evaluate P_sigma(0)=V in the ideal algorithm.

For every integer t and every positive j, I_sigma contains c-t sigma(a)^j, so C_sigma divides its norm (when zero, interpret divisibility of zero literally). For primes p>n, also compare normalized c/L^(2q) and a/L^2 modulo p, since L is a unit there. If the norms of two nonzero such differences have small gcd for every sigma, their lcm is an upper bound on M by divisibility. This is an optional height route; no asymptotic bound is established.

## 3. Consequences for the actual common kernel

Under UV square write U=D x^2, V=D y^2 with squarefree D. Then D divides M. Moreover #253/#305 lift filter gives ord_(q^2)(p)=ord_q(p)=f_p odd for every p|D; the real residue degree equals f_p (an odd order cannot contain -1). Hence
    prod_(p|D) p^ord_q(p) | M.
Using #341's stripped real index K_real and ordinary complex index J, the same weighted divisor divides gcd(M,K_real,J). The nonsplit part additionally divides the content product G_q of #340 (unweighted). Under #301's explicit RH/Dirichlet GRH and nontrivial kernel hypotheses, the above-degree fully split common odd mass is at least c1*q - O(q^(2/3) tau(q-1) log q) - O(1) - log G_q; it is bounded above by log M (or its prime-to-small-support part). No RH or GRH is needed for the matching theorem itself. This gives a new actual integer to bound; it does not assert it is small enough.

An unconditional certificate is sf(U) not dividing M, or equivalently a private odd prime; one can avoid factorization by taking the private portion of U supported outside M using repeated gcd division and testing that portion for nonsquareness. The latter certificate is sufficient but need not be equivalent because common-support primes can have unequal valuation parity. If M=1, UV is square iff U and V are both square. The D=1 case is still open. This is an exact shared-support extraction in a smaller field, related to #235's modular private support saturation and #268's full cross content, not a claim that exact shared support was previously unavailable.

## 4. Exact coefficient and lattice algorithm

Use Z[X]/(X^(q^2)-1), with cyclic multiplication. First compute the symmetric vector b for A(X)A(X^-1), using every harmonic coefficient including L at the constant term. The lower vector is (sum_{i=j mod q} b_i)_j. Compute the cyclic product
    w(X)=prod_{k=0}^{q-1} b(X^(1+kq)).
The kernel of Gal(Q(zeta_(q^2))/Q(zeta_q)) permutes these factors. Therefore coefficients w_{r+jq} are constant in j for each 1<=r<q. Their contributions vanish at zeta_(q^2) by the geometric sum. The remaining coefficients w_{jq} give c in Z[zeta_q]; symmetry gives its real expression. This is the actual relative norm of the conjugate product, including all q upper lifts.

Put T_0=2, T_1=X, T_(j+1)=X T_j-T_(j-1). Convert a symmetric q-vector v to v_0+sum_{j=1}^m v_j T_j(X) in Z[X]/(1+sum_{j=1}^m T_j(X)). This is O_K, since the maximal real cyclotomic ring of integers is Z[zeta_q+zeta_q^-1]. For each sigma represented by s=1,...,m, substitute T_s(X) in a. Write multiplication matrices A_sigma,C in the power integral basis. The columns of [A_sigma | C] span I_sigma over Z; the absolute determinant of its column Hermite normal form is C_sigma. This uses m-by-2m integer matrices, not a degree q*m upper norm multiplication determinant or all q*m^2 real cross pairs. Relative product coefficient sizes may be large; no runtime superiority over #235 is asserted.

## 5. Checks and strict fixed-target filter

Exact Python/SymPy replay:
- q=3,5,7: lower/relative upper determinants agree with independently computed full cyclotomic resultants. Bit lengths (U,V): (22,68), (138,693), (427,2998). Every matching ideal index is 1. These degrees are already covered by earlier work.
- synthetic q=7,p=29: real roots 3,7,18; a=(X-3)(X-7), c=(X-18)^2. Both norm valuations equal 2; matching indices [1,29,29], giving max depth 1. Thus the matching lcm cannot be silently identified with gcd(U,V).
- seven actual split-prime rows from #341. At q=29,p=33641>q^3, both complex and real cross indices have one equal-value pair, yet no simultaneous zero in the relative matching test. Therefore M is a p-unit even though both previous indices are divisible by p. This is a strict false-positive exclusion for the intersection, not a newly solved degree or actual odd/odd collision.

## 6. Limits and handoff

No universal nonsquareness, no D=1 exclusion, no pointwise upper bound at the O(q) scale, no change to the GRH spectral barrier or growing local detector barriers, no new finite frontier. Main proof graph is still in exploration with only target node; no changes to Target/Result/graph/STATUS/route/verifier. Specified PR descriptions reviewed; #340/#341 prose read and #268/#262/#275/#335 compared. Latest #353 is a separate family result. Full patches of all requested PRs have not been audited.

Lean 4.36.0 now compiles `Yamamura.Research.PrimeSquareRealRelativeMatching` with no `sorry`: kernel-checked finite lcm/gcd divisibility cores, exact q=29 hard prime-square dimensions, and replay dimensions. Maximal-real relative norms, ideal-sum valuations, Galois prime transitivity, matching lcm ideals, norm-pencil contents, cyclic relative products, small-rank HNF certificates, and actual resultant bridges remain unformalized. Local verification: PASS Python/SymPy checker (3 exact norm pairs q=3,5,7 against independent full resultants, 7 actual split-prime rows including q=29,p=33641 strict false-positive exclusion, synthetic positive matching depth control); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully.
First formal goal: norm of a sum of ideals in a Dedekind domain and Galois prime transitivity; first mathematical goal: bound the above-degree split part of M for the actual coefficients or derive a private nonsquare, and independently exclude D=1. Replay:
    python3 Yamamura/Research/check_prime_square_real_relative_matching.py
    lake exe cache get
    lake env lean Yamamura/Research/PrimeSquareRealRelativeMatching.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## Lean verification status

`Yamamura.Research.PrimeSquareRealRelativeMatching` now compiles under Lean 4.36 and is kernel-checked: the matching lcm divisibility core `lcm a b ∣ gcd u v` and its list-fold generalization `foldr lcm 1 ∣ gcd u v` (the `M ∣ gcd(U,V)` input). Registered as graph node `real-relative-matching-input`. Ideal sum valuation, Galois prime transitivity, the max-matching valuation formula, and pencil content extraction remain unformalized.
