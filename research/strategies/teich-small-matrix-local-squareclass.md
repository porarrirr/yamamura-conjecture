# All-depth small Teichmüller determinant and boundary-inclusive tame transfer

Refs #1 (target/exploration; scope comment 7549276756), #202/#214/#248/#283/#345/#354/#368/#371/#372, latest PR metadata through #372. Primary role: mathematical research. No selected route or final claim.

## 1. Exact ramified precision boundary (paper proof)

Let n=s²>1 be odd, p an odd prime <=n, e=floor(log_p n), m=floor(n/p^e), a=v_p(n), P=p^a, r=n/P and A=p^e F_n. Thus A is integral over Z_p, m<p, and a<=e. For a>0 put h=e-a+1. In a finite splitting field with v(p)=1, let z in mu_r and xi in mu_P. For a term with j divisible by P the difference between its values at z xi and z is zero. Otherwise put k=a-v_p(j)>=1. If xi^j is not 1, its order is at most p^k, so

    v((p^e/j) z^j (xi^j-1)) >= e-a+k+1/(p^(k-1)(p-1))
                              >= h+1/(p-1).

The last inequality is equality for k=1; for k>=2 use 1/(p-1)<=1 and positivity. This uses the standard valuation of a primitive p-power root minus 1 (the cyclotomic Eisenstein polynomial), not a separable reduction of X^n-1. Summation gives v(A(z xi)-A(z)) >= h+1/(p-1).

**Boundary improvement over #372:** if every tame evaluation, including A(1), has valuation <=h (not merely <h), the ratio A(z xi)/A(z) reduces to 1. The product over the critical roots omitting (1,1), divided by A(1)^(P-1) times (prod_{z in mu_r, z !=1} A(z))^P, is Galois invariant and belongs to 1+p Z_p. Hence it is a square. The condition is exactly that each tame evaluation is nonzero modulo p^(h+1). This is independent of m and permits the boundary h=e-a+1 for all bands; #345 provides related deeper exact-tower statements in a more specialized geometry. No claim of priority on the root-minus-one valuation.

For n odd square, the actual discriminant is

    disc(F_n) = n p^(-e(n-1)) prod_{w in mu_n,w !=1} A(w).

Indeed F_n'=G_n=(X^n-1)/(X-1) is monic and the discriminant sign is +1. Its prefactor is a rational square. The identity factor A(1)^(P-1) is a square, P is odd, and the previous quotient is a local square. Thus the local square class is that of the actual tame product T=prod_{z in mu_r,z !=1} A(z). Also the exact valuation is a-e(n-1)+(P-1)v(A(1))+P v(T). For a=0, this is an identity with T the full critical product, no precision condition. In the ramified case deeper singular evaluations are explicitly outside the theorem.

## 2. All-depth compressed square-class certificate (paper proof)

Assume e>=1 and set H=m H_m in F_p[X], monic of degree m, with H_m=sum_{j=1}^m X^j/j. Put G=G_r and g=gcd(H,G mod p), monic, C=(G mod p)/g. Since p does not divide r, G mod p is squarefree, so g is squarefree even when H is not. Let d=deg g<=m-1 since H has the factor X and G(0)=1.

The nonsingular product has residue

    c = m^(-deg C) (-1)^(m deg C) Res(H,C) in F_p^*.

Proof: A mod p=H_m(X)^(p^e); Frobenius fixes the resultant in F_p. Roots reducing to C are units. Reverse the resultant and extract the scalar to get c. To compute C mod H without materializing G or C, reduce G modulo g H and divide the remainder by g exactly. This gives C mod H; the intermediate degree is at most 2m-1. Compute the geometric remainder by binary powering as in #202. Likewise obtain g from G mod H. No assumption of complete splitting.

For any integer t>=1, choose any monic integral coefficient lift g0 of g. If d=0 the singular determinant is 1. Otherwise consider the finite free algebra B_t=(Z/p^t)[X]/g0, x its generator. Set J to any positive multiple of the degrees of the irreducible factors of g with J>=t-1 (lcm(1,...,d) works as a base multiple). Put z=x^(p^J). The reduction of z is x, and z^r=1: x^r=1 mod p and each raising to p increases the p-adic congruence by at least one. Equivalently in B=Z_p[X]/g0, which is finite etale and a product of unramified integer rings, z is congruent modulo p^t to the unique rth-root lift of x. Thus its conjugates are exactly the critical roots reducing to g. No need to lift the full polynomial G_r or factor over Q_p.

Evaluate the actual normalized polynomial by the exact denominator-layer identity modulo p^t:

    A(z) = p^e + sum_{k=max(0,e-t+1)}^e p^(e-k)
                          sum_{1<=j<=floor(n/p^k), p∤j} z^(j p^k)/j .

Only at most m p^(t-1)+p^(t-1) denominator positions are needed at fixed depth (the largest prefix has length <(m+1)p^(t-1), and the disjoint denominator strata correspond to that prefix). This is the actual polynomial, including the constant. The matrix M_t of multiplication by A(z) on the power basis has size d, not r-1 or n-1.

Perform modular row/column elimination with minimal-valuation nonzero pivot, tracking swaps and the first unit digit of each pivot. If a zero remaining block is encountered, the precision is inconclusive. Otherwise all elementary divisor exponents lambda_i<t. The finite etale product decomposition implies that each singular tame root valuation occurs among these exponents with its residue-degree multiplicity. To see that no determinant precision is lost even if the total valuation is >=t: any lift M of the matrix is equivalent over Z_p to diag(p^lambda_i) by invertible matrices; another lift differs by p^t E, hence after factoring M its determinant differs by a factor in 1+p Z_p. Thus the sum V of pivot valuations and product U of their normalized unit digits with permutation sign give the exact valuation and normalized unit of the singular determinant, even when the determinant itself is zero modulo p^t. The determinant is the actual product of singular tame evaluations. Consequently

    v(T)=V,   unit(T) mod p = c U,
    T nonsquare in Q_p iff V odd or (c U / p)=-1.

In particular odd-degree Frobenius orbits of odd evaluation depth contribute odd parity; even-degree orbits do not, but their normalized units must still be retained. This works beyond the first-order split formulas of #248 and the selected nonsplit rows of #371. For ramification use t=h+1, and additionally check A(1) nonzero mod p^t, obtaining Section 1. For p∤n, increase t as needed; no uniform bound on the required depth is asserted.

## 3. Explicit remaining universal existence problem

A sufficient pointwise selection statement, with no GRH hypothesis, is: for each odd s with n=s² in the third dyadic quarter beyond the independently checked prefix, there exists an odd prime p<=n with e>=1 and precision t>=1 such that the preceding modular matrix algorithm terminates with every pivot nonzero, (V odd or Euler(c U)=-1), and either p∤s or t=e-v_p(n)+2 with A(1) nonzero modulo p^t.

This formulation is a concrete small-degree, variable-depth certificate target, not a proof of its universal existence. It avoids actual cyclotomic norm factorization and global cancellation; it includes unit-only witnesses, indispensable by #248's n=49 control. It may be stronger than Yamamura: primes >n or ramified deeper witnesses are not included. #214's fixed-sign pairing and #353/#355's progression families do not establish this selection statement. #283's conductor restriction does not give it under GRH either. No new degree coverage or universal theorem is claimed.

## Verification

Independent local Python/SymPy arithmetic: eight selected cases comparing sparse coefficient layers to direct summation, compressed Teichmüller matrix signature to full tame multiplication, and normalized singular determinant to exact integer determinant. Cases include n=25,p=11 (odd valuation), n=49,p=19,23 (nonsingular negative characters), and n=12321,p=37 (ramified boundary, depth h=1; known tower control, not new coverage). Initial larger sweep timed out; not counted. The actual ramified valuation transfer is the paper proof above, not a full resultant computation at the large degree. Lean 4.36.0 now compiles `Yamamura.Research.TeichSmallMatrixBoundary`: kernel-checked numerical boundary lower bound, exact hard ramified dimensions, and replay dimensions. Finite étale roots, Teichmüller multiplication matrices, minimal-valuation pivot recovery, determinant precision stability, complementary unit factorization, actual discriminant/critical-product bridge, and pointwise prime selection remain unformalized. Local verification: PASS Python/SymPy checker (8 exact compressed-versus-full tame signatures including 12321,p=37); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. Draft per AGENTS.md.

Next: compile the numerical lemma; formalize the finite etale Teichmüller lifting and determinant stability; then integrate the actual critical product bridge. First mathematical gap remains the pointwise prime and precision selection statement.

    python3 Yamamura/Research/check_teich_small_matrix.py
    lake exe cache get
    lake env lean Yamamura/Research/TeichSmallMatrixBoundary.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

No Target/Result/graph/route/verifier changes; no formal promotion.

## Lean verification status

`Yamamura.Research.TeichSmallMatrixBoundary` now compiles under Lean 4.36 and is kernel-checked: the numerical boundary inequality `h+1/(p−1) ≤ h+k−1+1/(p^(k−1)(p−1))` for `p≥3, k≥1` (the fractional-depth improvement input). Registered as graph node `teich-boundary-input`. Finite étale lift, determinant stability, Teichmüller multiplication matrix, and the actual critical product bridge remain unformalized.
