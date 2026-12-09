# Relative-norm cross indices with exact degree-prime normalization

Refs #1 (target/exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7548527663), #235/#253/#262/#268/#270/#275/#283/#301/#305/#307/#308/#310/#311/#312/#318/#322/#325/#328/#337/#339/#340/#341/#345/#346/#348 and concurrent work through #353. Primary role: mathematical research. Candidate prose proof, not a universal proof.

The distinct delta is to collapse the upper actual critical values by the relative norm before building two cross indices, one in the lower complex cyclotomic field and one in its maximal real subfield. The power comparison gives exact degree-prime valuations, preserves all-depth collision bounds, and strictly improves the intersection of the older complex and real indices at genuine split primes. Credit #268 for exact collision content: the present indices do NOT improve that exact support identity or claim a better asymptotic height. Credit #311/#322 for the relative projection and rational q-adic congruences, #337 for the actual relative norm setting, #340 for nontrivial residue-degree content, and #341 for the real product index.

## 1. Definitions and exact normalized indices

Let q>=5 be prime, n=q^2, L=lcm(1,...,n), A=L F_n with F_n(X)=1+sum_{j=1}^n X^j/j. Set e=q-1, m=e/2, K=Q(zeta_q), E=Q(zeta_(q^2)), with compatible primitive roots. For a primitive qth root x put

    a_x=A(x),
    b_x=product_{y^q=x} A(y) = N_(E/K)(A(y)),
    r_x=a_x a_(x^-1),
    s_x=b_x b_(x^-1).

Here each y in the fiber is primitive of order q^2. In particular b_x is an algebraic integer in K. The quantities r_x,s_x are in K^+, indexed by primitive qth roots modulo inversion. Their absolute norms are EXACTLY U=R_q, V=R_(q^2), respectively; in the complex field the absolute norms of a_x,b_x are also U,V. Positivity and nonvanishing of the original critical values/norms are as in #270/#341. The same F_n, including constant 1, is used in both layers.

Define positive absolute products

    J_c = |product_{x,z primitive qth roots} (b_z-a_x^q)|,
    J_r = |product_{[x],[z] primitive qth roots modulo inversion}
                    (s_z-r_x^q)|.

There are e^2 complex pairs and m^2 real pairs, versus q e^2 and q m^2 pairs in the direct upper/lower comparisons. By Galois invariance both products are rational integers. Nonzero and exact degree-prime valuations are proved below.

Let M be the product of primes p<=n, p!=q, with floor(n/p^k)=1, where p^k is the largest p-power <=n. Define

    K_c = J_c / q^(e(2e+1)),
    K_r = J_r / (q^(m(3m+1)) M^(m^2)).

**Theorem.** These are positive integers, prime to q. K_c is also prime to M. For every p!=q and every extension of v_p normalized by v_p(p)=1 to the cyclotomic splitting field, write c_x=v_p(A(x)) for lower roots and d_y=v_p(A(y)) for upper roots. For the real roots use c^+_[x]=c_x+c_(x^-1) and d^+_[y]=d_y+d_(y^-1). Then

    v_p(K_c) >= sum_{x,y} min(c_x,d_y),
    v_p(K_r) >= sum_{[x],[y]} min(c^+_[x],d^+_[y]).

In particular, at any prime p with odd valuation in BOTH U and V, put f=ord_q(p). The existing upper lift filter (#253/#305/#312) gives f=ord_(q^2)(p), and oddness of norm valuation gives f odd. Then

    min(v_p(U),v_p(V))*f <= min(v_p(K_c),v_p(K_r)).

These inequalities do not assume splitting, simple roots, bounded p, GRH, or global squareness.

## 2. Exact q-adic normalization, including the real second-order charge

Work in the local cyclotomic integer rings O_1=Z_q[zeta_q], O_2=Z_q[zeta_(q^2)]. Put u=L/q^2 (a q-unit), B=A/u=q^2 F_n, C=1+q^2, H=sum_{j=1}^{q-1}1/j, ell(X)=sum_{j=1}^{q-1} X^j/j, W(X)=sum_{1<=j<q^2, q not dividing j} X^j/j.

For y^q=z primitive qth root and x any primitive qth root, the exact identities are

    B(y)=C+q ell(z)+q^2 W(y),
    B(x)=C+q H+q^2 W(x).

W(y) belongs to q O_2: group j=qt+r, with 1<=r<q and 0<=t<q, and use sum_t z^t=0 after reducing coefficients modulo q. W(x) belongs to q O_1 by the same grouping, now using x^q=1 and q equal terms modulo q. Reflection j -> q-j gives 2H=-q sum j^(-2) mod q^2; the inverse-square sum vanishes mod q because q>=5 and multiplication by a unit with square !=1 permutes nonzero residues. Hence H belongs to q^2 Z_q. In particular B(x)=C mod q^3.

Let b'_z=b_z/u^q and a'_x=a_x/u=B(x). In the relative norm product for B(y), expand around C+q ell(z). The relative trace of W(y) is exactly zero: each monomial has exponent not divisible by q, and the relative Galois orbit sums to zero. Every product of at least two factors q^2 W(y) belongs to q^6 O_2. The norm is in O_1 and q^6 O_2 intersect O_1=q^6 O_1, so

    b'_z=(C+q ell(z))^q mod q^6 O_1.

This is an element-level version of the projection used in #311, before the absolute norm. Modulo q^3, the binomial expansion gives

    b'_z-(a'_x)^q = q^2 C^(q-1) ell(z) mod q^3 O_1.

Let pi=z-1; it is a uniformizer of O_1 and v_pi(q)=e. The polynomial ell(1+pi) has constant H, linear coefficient q-1, and integral higher coefficients. Thus v_pi(ell(z))=1. Since 2e+1<3e, the valuation of the difference is EXACTLY 2e+1, for EVERY x,z. Multiplication by the q-unit u^q does not change it. This proves nonvanishing of every complex pair and v_q(J_c)=e^2(2+1/e)=e(2e+1).

For the real product, let bar denote complex conjugation and set S=(ell(z)+ell(z^-1))/q. Reindexing the sum gives the exact identity

    S = sum_{j=1}^{q-1} z^j/[j(q-j)].

Expand in pi=z-1. The constant coefficient is 2H/q in q Z_q; the linear coefficient is H in q^2 Z_q; the quadratic coefficient modulo q is

    sum_{j=1}^{q-1} (j-1)/(2(q-j)) = 1/2 mod q.

(The last equality is reduction modulo q, using sum 1/j=0 and q-1=-1.) All higher coefficients are q-integral. Hence S=(1/2)pi^2 mod pi^3, while ell(z)=-pi mod pi^2 and ell(z^-1)=pi mod pi^2. Therefore

    C S + ell(z)ell(z^-1) = -(1/2) pi^2 mod pi^3,

of exact pi-valuation 2. The relative norm formula above gives

    s_z/u^(2q) = (C^2+q^2(C S+ell(z)ell(z^-1)))^q mod q^6.
    r_x/u^2 = C^2 mod q^3.

Expanding the first qth power modulo q^4, and using the second after raising to q, yields

    (s_z-r_x^q)/u^(2q)
      = q^3 C^(2q-2) (C S+ell(z)ell(z^-1)) mod q^4 O_1.

Consequently the difference has exact pi-valuation 3e+2<4e, for EVERY pair, including the real subfield pairs. Its normalized rational q-valuation is 3+1/m. Hence J_r is nonzero and v_q(J_r)=m^2(3+1/m)=m(3m+1). This is a different invariant from the absolute rational ratio V/U^q in #311/#322. In particular the real leading coefficient does not depend on non-Wolstenholme hypotheses.

## 3. Band-one removal and all-depth inequalities

For p|M, let h=p^k be its largest power <=n. Modulo p, A(X)=t X^h with t=L/h a unit. Indeed h is the only denominator with full p-valuation. All actual critical values are units. Since q is odd, product_{y^q=z} y=z, so

    b_z-a_x^q = t^q(z^h-1) mod p.

The right side is a unit in the unramified splitting field: z has order q after reduction and gcd(q,h)=1. Hence p does not divide J_c. For the real product r_x=t^2 and s_z=t^(2q) mod p, so every real difference is divisible by p. Thus M^(m^2) divides J_r, and removing it loses no common norm support or depth because all original critical valuations at these primes vanish. This also proves the integrality claimed in Section 1.

For p!=q all the relevant valuations are nonnegative integers, because the cyclotomic extension is unramified. Since

    v_p(b_z) = sum_{y^q=z} d_y,

the ultrametric inequality gives

    v_p(b_z-a_x^q) >= min(q c_x, sum_{y^q=z} d_y)
                    >= sum_{y^q=z} min(c_x,d_y).

The second inequality follows by bounding the sum on the right separately by q c_x and by sum d_y. Summing over all lower pairs proves the complex bound. For real pairs, the map [y] -> [y^q] has exactly q points in each fiber, and s_z is the product of the corresponding actual upper real products. The identical argument proves the real bound. Stripping q and M preserves these inequalities at p!=q, as just shown.

If p has odd valuation in both actual norms, p!=q (both are q-units). Apply the established lift filter to get the common odd residue degree f. Each Frobenius orbit of lower and upper roots has length f; the same holds modulo inversion because f is odd. For nonnegative orbit valuations A_i,B_j,

    f^2 sum_{i,j} min(A_i,B_j)
       >= f^2 min(sum_i A_i,sum_j B_j)
       = f min(v_p(U),v_p(V)).

For the inequality, sum the minima first over j and then over i, using sum_j min(a,b_j)>=min(a,sum_j b_j), and then sum_i min(a_i,b)>=min(sum_i a_i,b). This proves the stated bound.

## 4. Global cut and combination with #340/#341

Suppose UV is a rational square, so U=D W^2,V=D Z^2 with a common positive squarefree D. Let J_old denote the complex cross index of #262 and K_old the stripped real cubic cross index of #341; either can be replaced by its valid weighted common-support version. Then the integer

    I = gcd(J_old,K_old,K_c,K_r)

satisfies

    product_{p|D} p^ord_q(p) divides I.

This is a simultaneous intersection, not a union. For the nontrivial-residue-degree part D_ns, #340 independently gives D_ns|G_q, where G_q is the product of gcds of lower/upper odd-subgroup contents. For the split part D_sp, every p|D_sp is 1 mod q^2. Thus D_sp divides the radical of I restricted to this residue class, and D_ns divides rad(gcd(I,G_q)). More strongly the orbit-weighted divisor above divides I. These conditions hold for every q>=5, not only hard-quarter q.

Under the additional RH/Dirichlet GRH and D>1 assumptions of #301, the log mass of common odd support above q^2 is at least c_1 q-O(q^(2/3) tau(q-1) log q)-O(1), c_1=0.292162488880... . The same mass is bounded above by log I (or by log of its explicitly eligible support, incorporating G_q). A bound on that eligible mass strictly below the #301 lower bound would contradict D>1. No such uniform height bound is proved here; #310/#312's spectral barrier is unchanged.

For explicit but coarse heights, put T=L(1+H_n), where H_n=sum_{j=1}^n 1/j. Each |a_x|<=T, |b_z|<=T^q. Thus

    K_c <= (2 T^q)^(e^2) / q^(e(2e+1)).
    K_r <= (T^(2q)/M)^(m^2) / q^(m(3m+1)).

The real bound uses nonnegative real r_x^q and s_z, both <=T^(2q). These do not reach the required exp(O(q)) scale. This is an independent integer intersection with exact q-adic stripping, not a claim of a uniform improvement in individual archimedean size. The already exact #268 collision content remains stronger for direct support detection. D=1 (both individual norms square) is not excluded by this cut.

## 5. Strict fixed-target controls

For p>n completely split, evaluate the actual F_n at all nonidentity nth roots and compute upper relative products in each q-fiber. Scaling by L is a p-unit and cancels in the qth-power comparison. Exact equality counts for ordinary complex cross values, ordinary real cross products (#341), new relative complex differences, and new relative real differences, in that order:

| q | p | old complex | old real | new complex | new real |
|---:|---:|---:|---:|---:|---:|
| 5 | 151 | 1 | 0 | 0 | 0 |
| 5 | 601 | 1 | 0 | 0 | 0 |
| 7 | 197 | 1 | 0 | 0 | 0 |
| 7 | 491 | 1 | 0 | 0 | 0 |
| 29 | 10093 | 4 | 1 | 0 | 0 |
| 29 | 33641 | 1 | 1 | 0 | 0 |
| 5 | 701 | 0 | 1 | 0 | 0 |

All rows have no actual zero in either block. The old counts/rows are credited to #335/#336/#341. In particular at q=29 the two primes divide both old indices but neither new index; the strict intersection improvement is for the FIXED constant 1, not an auxiliary shifted polynomial. The p=33641 case lies above q^3 in the shallow lifting region. These are false-positive exclusions of the older index intersection, not actual odd/odd collisions or new degree coverage; #268 or a direct gcd also excludes them.

Exact integer relative norm products at q=5,7 give v_q(J_c)=36,78 and v_q(J_r)=14,30, respectively, and verify M removal. Stripped index bit lengths are (2702,1289) and (17818,8612). Modular cyclotomic ring checks modulo q^4 verify the predicted pi-valuations for 552 conjugate pairs for each index, at q=5,7,11,13,17. The standard-library arithmetic plus SymPy primality/primitive-root checker was executed locally, PASS. No floating point and no factorization of the large indices needed.

## 6. Concurrent comparison through #369

After submission, reviewed the concurrent PR metadata #354–#369 and the full descriptions of #362/#363/#366/#367/#369. Credit #356/#358–#361/#363–#365 for synchronized complex-real pair ideals, #362/#367 for exact real collision content, #366 for maximal-real relative-norm matching ideals, and #369 for exact excess factorization. In particular the q=29,p=33641 exclusion was independently obtained by #356/#362/#363/#366 and is not new relative to those PRs. The exact content C from #362 divides K_r by the pair-minimum theorem above; #366's lcm of matching norms also divides K_r because each corresponding ideal valuation is bounded by the relative power difference, and all norms are q-units on the common support. These statements explain why no superiority to those exact-support approaches is claimed. The distinct contribution is the uniform element-level q-adic leading valuations and the two explicit normalized power-difference indices, including their exact band-one behavior. They may be used as independent necessary integer constraints without an ideal HNF computation.

For completeness the weighted divisor can be strengthened to product_{p|D} p^(ord_q(p)^2), since both odd norm valuations are positive multiples of their common residue degree f. This follows immediately from the displayed all-depth bound, and is already implicit in older bounds and made explicit in #359/#369; no novelty claim for this strengthening.

## 7. Status and handoff

Latest PR metadata through #369 reviewed; focused mathematical notes for #311/#340/#341/#339 examined; not an exhaustive line-by-line audit of every referenced PR. Lean 4.36.0 now compiles `Yamamura.Research.RelativeNormCrossIndex` with no `sorry`: kernel-checked list fiber/minimum inequality, exact q=29 hard prime-square dimensions, and replay dimensions. Relative norm projection, q-adic uniformizer expansions, power-difference conjugate products, weighted collision valuations, forced band-one normalization, local cyclotomic norm, integer index/HNF, and actual resultant bridges remain unformalized. Local verification: PASS Python/SymPy exact checker (552 conjugate-pair checks per index modulo q⁴, 2 exact integer index calculations, 7 actual split-prime rows including q=29,p=10093,33641 exclusions); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. No Target/Result/graph/route/STATUS/workflow/verifier changes and no formal promotion. Draft under AGENTS.md.

First mathematical gap: derive a uniform bound or exclusion for the actual eligible prime support of I, particularly split large shallow-lift primes, and independently rule out D=1. First formal gap: verify the elementary list lemma, then construct the relative cyclotomic norm and prove the local expansions and valuation bridges. Reproduce:

    python3 Yamamura/Research/check_relative_norm_cross_index.py
    lake exe cache get
    lake env lean Yamamura/Research/RelativeNormCrossIndex.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## Lean verification status

`Yamamura/Research/RelativeNormCrossIndex.lean` now compiles under Lean 4.36 and is kernel-checked: the elementary fiber inequality `∑ min a b ≤ min(len·a)(∑ l)` (the pair-minimum transportation input). Registered as graph node `relative-norm-cross-input`. Relative norm projection, uniformizer expansions, exact q-adic valuations `e(2e+1)`/`m(3m+1)`, and weighted collision valuation remain unformalized.
