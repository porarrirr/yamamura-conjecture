# Pair-aligned real collision ideals for actual prime-square harmonic norms

Refs #1 (target/exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7548368170), #235/#253/#262/#270/#275/#301/#305/#307/#308/#310–#312/#318/#322/#325/#328/#337/#339/#340/#341/#345/#346/#348/#352/#353. Primary role: mathematical research. Candidate prose proof; not a complete proof. Credit #341 for the real-product index and #340 for content extraction. The distinct delta is taking the intersection at the SAME real root pair before taking rational ideal norms; the old rational gcd can combine unrelated pairs.

## 1. Actual data and the aligned index

Let q be an odd prime, n=q^2, L=lcm(1,...,n), A(X)=L(1+sum_{k=1}^n X^k/k), eta a primitive n-th root, and K=Q(eta+eta^-1). Write U=Res(Phi_q,A), V=Res(Phi_n,A). These are the actual positive norms. For a root z put b(z)=A(z)A(z^-1). This is #341's real critical product B(z+z^-1).

For every a in {1,...,(q-1)/2}, put z=eta^(qa), w=eta and define algebraic integers in K:
    
    d_a = product_{i,j in {1,-1}} (A(z^i)-A(w^j)),
    e_a = b(z)-b(w),
    I_a = (d_a)+(e_a) in O_K.

Complex conjugation preserves both products, so they lie in the maximal real field. Both are nonzero: the real part of F at nonidentity n-th roots is strictly increasing in Re(z), by the integral representation in #270/#341 (differentiate Re(z/(1-tz))=(Re(z)-t)/(1-2t Re(z)+t^2) under the integral with weight 1-t^n). Thus every cross difference is nonzero; #341 proves the same strict order for the real products. Consequently each ideal has finite positive index.

Let M_raw=product_a N_K(I_a), where N_K(I)=[O_K:I]. Let M be obtained by removing q and all leading-band-one primes (as defined in #341) from M_raw. They do not divide U or V: q is a unit on the actual critical values by reduction of the q^2 monomial, and band-one reduction of A is a unit monomial. All claims about M below concern actual A, including constant term L.

## 2. Comparison and weighted lower bound

The Galois group of K acts freely on the upper real roots, and each orbit of lower/upper real pairs has exactly one representative with w=eta up to inversion. There are (q-1)/2 such orbits, indexed by a. Therefore product_a N_K((d_a)) is the absolute unnormalized complex cross resultant J_raw; product_a N_K((e_a)) is the absolute unnormalized real cross resultant K_raw. Each I_a contains both principal ideals, so its norm divides both norms. Hence

    M_raw | gcd(J_raw,K_raw).

At p outside the stripped primes, all root differences used in the cubic normalizations of #275/#341 are p-units (distinct prime-to-p roots of unity stay distinct; equality of real coordinates means equality up to inversion). Thus M divides the gcd of the corresponding stripped, normalized indices, not just their unnormalized versions. No comparison of signs is needed.

For any prime p != q work in the unramified cyclotomic splitting field, with v(p)=1. For a real pair represented by z,w write
    a_i = v(A(z^i)), b_j = v(A(w^j)) (i,j=+1,-1).
All are nonnegative. Ultrametricity and the definition of d give
    v(d) >= sum_{i,j} min(a_i,b_j)
          >= min(sum_i a_i,sum_j b_j).
The last inequality follows twice from min(x+y,t)<=min(x,t)+min(y,t). Independently v(e)>=min(v(b(z)),v(b(w)))=min(sum_i a_i,sum_j b_j).
Therefore v(I)=min(v(d),v(e)) is at least min(v(b(z)),v(b(w))). For p outside the removed primes, summing over all real pairs gives

    v_p(M) >= sum_{x,y} min(v(B(x)),v(B(y)))
            >= min(f_upper^+ v_p(U), f_lower^+ v_p(V)).

Indeed ideal norm valuations are sums over embeddings in an unramified splitting field, and each Frobenius orbit has size f_d^+=min{k>=1:p^k=+/-1 mod d}. Grouping each side by those orbits yields the last inequality by the same elementary minimum inequality. At removed primes both norm valuations vanish, so the lower bound is vacuous (the ramified q is excluded from the formula).

In particular, under UV square let D=sf(U)=sf(V). For every p|D the #253/#305 lift filter gives ord_q(p)=ord_n(p)=B_p, odd by norm valuation divisibility. Since odd order cannot contain -1, f_lower^+=f_upper^+=B_p. Thus

    product_{p|D} p^B_p | M.

This strengthens #341's rational gcd bound, with its full residue-degree weight. It is independent of a prime cutoff.

## 3. Combine with #340

Let G_q be the product, over odd prime ell|q-1, of the gcd of the two actual coset-transversal contents C_(q,ell), C_(q^2,ell) of #340. Let M_s be the portion of M supported on primes p=1 mod q^2, and M_o be the portion supported on primes with ord_n(p)=ord_q(p)>1 odd. Under the square hypothesis write D=D_s D_o accordingly. Then

    D_s | M_s,     D_o | gcd(M_o,G_q),
    D | M_s gcd(M_o,G_q).

These are prime-support restrictions, not a factor independence claim. With the prime-to-q lift filter, all remaining primes in M can be discarded. Retain the residue-degree-weighted bound in Section 2 separately (it is generally stronger than the unweighted one). Under the hypotheses of #301, if D>1 the common large-prime log mass lower bound must be satisfied by this smaller actual integer, or its above-degree part. A strict upper bound below #301's lower bound would disprove cancellation for that input. No universal O(q) upper estimate is established. If M=1, or the eligible part is 1, UV square implies D=1; an independent proof of individual nonsquareness would then suffice.

## 4. Strict actual countermodel to equality of the two filters

At q=29, n=841 (hard third quarter), p=33641=40*q^2+1>q^3, reduce the ACTUAL F with its constant 1 at all nth roots using modular inverses (p>n). There is exactly one oriented complex cross equality and exactly one real-pair product equality, but they occur at DIFFERENT real pairs. No pair satisfies both. Thus p divides both old cross indices even after cubic normalization and band-one stripping, but p does not divide M. There are no simultaneous actual zero pairs. This is a genuine strict exclusion of a false-positive fully split candidate, not an actual odd/odd collision nor a new degree certificate. The two separate collision counts agree with #341; the pair matching is the new check.

Additional controls q=5,p=601 and q=7,p=491 give one complex and zero real matches, reproducing #341. Exact q=3,n=9 ideal norms computed as lattice indices using Hermite normal form in Z[eta] (extension degree 2 from the real field, take exact square root of ideal norm). Bit lengths of unnormalized J_raw,K_raw,M_raw are 132,68,15. Independent actual U,V resultant/determinant gcd is 1; divisibility checks passed. This integer test is not a hard degree. A combined larger HNF run did not finish within the execution limit; the bounded q=3 replay passed. No claim of efficient HNF at large q.

## 5. Status and handoff

No universal nonsquareness, no D=1 exclusion, no upper mass bound, no new finite degree coverage, no resolution of the spectral or growing local-pool barriers. This is a sharper global necessary condition with a strict actual example. Main/Target/Result/proof graph/STATUS/route/verifier untouched. Lean 4.36.0 now compiles `Yamamura.Research.PrimeSquareAlignedCollisionIdeals` with no `sorry`: kernel-checked minimum splitting and four-way oriented pair bounds, exact q=29 hard prime-square dimensions, and replay dimensions. Conjugation invariance, ideal sum/norm divisibility, unramified valuation sums, orbit grouping, q-stripping, exact lattice HNF, actual resultant bridges, eligible split mass bounds, and D=1 exclusion remain unformalized. Local verification: PASS Python/SymPy checker (exact modular rows q=5,7,29 and q=3 lattice HNF/divisibility controls); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. The checker was transcribed from the locally executed Python/SymPy code. First formal obligation: conjugation invariance and ideal sum norm divisibility, then unramified valuation sum and orbit grouping. First mathematical gap: prove a uniform upper bound on the eligible prime mass of the aligned ideal norm product (particularly the fully split part), or derive individual nonsquareness to eliminate D=1.

Replay:
    python3 Yamamura/Research/check_prime_square_aligned_collision_ideals.py
    lake exe cache get
    lake env lean Yamamura/Research/PrimeSquareAlignedCollisionIdeals.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## Lean verification status

`Yamamura.Research.PrimeSquareAlignedCollisionIdeals` now compiles under Lean 4.36 and is kernel-checked: the elementary pair valuation inequality controlling the aligned ideal valuation sum, plus hard prime-square dimensions. Registered as graph node `aligned-ideal-pair-input`. Conjugation invariance, ideal norm divisibility, the unramified orbit sum, and the weighted bound `v_p(M) ≥ min(f⁺ v_p(U), f⁺ v_p(V))` remain unformalized.
