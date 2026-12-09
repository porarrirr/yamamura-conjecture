# Aligned real/complex ideal collision index for the actual prime-square norms

Refs #1 (target/exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7548363109), #235/#253/#301/#305/#307/#308/#310/#311/#312/#318/#322/#325/#328/#335/#336/#337/#339/#340/#341/#342/#345/#346/#348/#353. Mathematical research; no universal claim.

Let q be an odd prime, n=q², L=lcm(1,...,n), A(X)=L(1+sum_{j=1}^n X^j/j), U=Res(Phi_q,A), V=Res(Phi_{q²},A). Write B(z+z^-1)=A(z)A(z^-1) as in #341. Work in K=Q(zeta_{q²}) and its maximal real subfield E. All ideals below are in the full ring of integers, not an arbitrary order.

## 1. Aligned ideal index

For roots x of order q and y of order q², set
    c(x,y)=(A(x)-A(y))/(x-y)^3,
    r(x,y)=(B(x+x^-1)-B(y+y^-1))/(x+x^-1-y-y^-1)^3,
    h(x,y)=product_{epsilon,delta in {+1,-1}} c(x^epsilon,y^delta).
Both c and r are integral: at stationary coordinates a,b, write P(a+T)-P(a)=T²Q(T); P'(b)=0 implies 2Q(b-a)=-(b-a)Q'(b-a). Thus the quotient by (b-a)^3 is integral away from 2, and at 2 the denominator is a unit by injectivity of reduction on odd-order roots (also on inversion classes). Stationarity for A follows from A'=L sum_{j=0}^{n-1} X^j and for B by differentiating the Laurent identity as in #341. Nonvanishing of c follows from the strictly increasing real part of A on distinct inversion classes and opposite nonzero imaginary parts at inverse roots (the integral formula below); r is nonzero by #341. h and r belong to E and are invariant under independent inversions.

For completeness the integral formula at a nonidentity n-th root z is F_n(z)=1+int_0^1 (1-t^n) z/(1-tz) dt. Its real part has derivative (1-t²)/(1-2t Re(z)+t²)^2 in Re(z) inside the integral, and its imaginary part is Im(z) times the integral of (1-t^n)/(1-2t Re(z)+t²), strictly positive multiplier. This proves the needed injectivity with fixed constant 1.

The real cross pairs split into (q-1)/2 Galois orbits, indexed by t in (Z/qZ)^*/{±1}: choose y=zeta_{q²}, x=y^{qt}. Indeed any real upper coordinate comes from a generator y^b up to inversion, and the lower coordinate is indexed by a/b modulo q up to sign. Each orbit has [E:Q] elements.

Define I as the product over these t of the positive absolute ideal norms of
    (r(x,y)) + (h(x,y)).
The ideal sum is the gcd of the principal ideals (not their intersection). Define I0=I/q^{v_q(I)}. Let J be the absolute ordinary complex cubic index (product of c over all complex cross pairs), and Kplus the stripped real cubic index of #341. Then
    I0 divides gcd(J,Kplus).
Proof: each ideal sum divides both principal ideals, so its norm divides both absolute element norms. The product of norms of r is the real cubic index; the product of norms of h is the absolute complex cubic index, because each real pair has exactly four orientations. At each p in #341's band-one factor M_n, p∤n and A mod p is a nonzero scalar times X^{p^a}. Distinct n-th roots have distinct images under that power. All c are p-units, so I is prime to M_n. Removing q gives the asserted stripped divisibility.

## 2. All-depth weighted lower bound and combination with content

For any p∤n, extend the normalized p-valuation to an unramified splitting field. For a given real pair put a_+=v(A(x)), a_-=v(A(x^-1)), b_+=v(A(y)), b_-=v(A(y^-1)). All denominators are units. The elementary inequality
    sum_{epsilon,delta} min(a_epsilon,b_delta) >= min(a_++a_-,b_++b_-)
follows twice from min(u,v)+min(u,w)>=min(u,v+w). Hence BOTH v(h) and v(r) are at least min(v(B(x+x^-1)),v(B(y+y^-1))). Taking the min of the two valuations (the ideal gcd) preserves this lower bound.

For an element of E, its absolute ideal norm sums valuations over embeddings into the unramified splitting field, with multiplicity f_p for each prime over p. The same applies to the ideal gcd by taking the embeddingwise min. Summing over the real-pair orbits therefore gives exactly the desired all-pair valuation sum. Group into Frobenius orbits of sizes f=f_q^+(p), g=f_{q²}^+(p), respectively. If the constant valuations on those orbits are A_i and B_j, the lower bound is fg sum_{i,j} min(A_i,B_j), at least fg min(sum_i A_i,sum_j B_j). Thus
    v_p(I0) >= min(g v_p(U), f v_p(V))       (p != q).
This does not assume square cancellation.

Under UV square let D=sf(U)=sf(V). By #253/#305/#341, p|D is prime to 2q and has odd B_p=ord_q(p)=ord_{q²}(p); both real orbit sizes equal B_p. Thus
    product_{p|D} p^{B_p} | I0.
Let D_sp and D_ns be the fully split and nonsplit parts of D. In particular D_sp D_ns³ | I0. Independently #340 supplies G=product_{ell odd prime | q-1} gcd(C_{q,ell},C_{q²,ell}) with D_ns | G, using exact compressed content valuations for ell|B_p. Combining gives D_ns³ | gcd(I0,G³), while D_sp divides the fully split prime part of I0. This is a common-kernel budget with different restrictions on the two sectors, not a proof that either is empty. Under #301's additional GRH and D>1 conditions, its lower mass estimate can now be compared to the aligned index rather than the coarser gcd. No bound of the needed O(q) scale is proved here.

## 3. Strictness at the fixed target

For p>n fully split, the cubic denominators are units. For each real pair count the four ordinary oriented complex collisions, the real product collision, and whether both occur on that same real pair. The latter is exactly the condition for p to divide I (in at least one orbit prime). Exact Horner evaluation of F_n at actual roots modulo p gives:

| q | p | primitive root of order q² | ordinary pairs | real pairs | aligned pairs | zero values |
|---:|---:|---:|---:|---:|---:|---:|
|5|601|128|1|0|0|0|
|7|491|42|1|0|0|0|
|29|10093|4096|4|1|0|0|
|29|33641|9880|1|1|0|0|
|5|701|124|0|1|0|0|

The ordinary/real counts are credited to #341. The alignment counts are the new comparison. At q=29 both primes divide gcd(J,Kplus), but neither divides I0: both are >n and neither is stripped. In particular 33641>q³ lies in #336's above-degree shallow-lift region (for the shifted polynomial). This demonstrates strict improvement over the global gcd, not actual norm cancellation or newly solved degrees. No auxiliary polynomial is substituted.

## 4. Verification and limits

Standalone Python 3.13.5 replay: 4096 elementary inequalities and all five actual rows PASS. Lean 4.36.0 now compiles `Yamamura.Research.AlignedCollisionIndex` with no `sorry`: kernel-checked four-way minimum inequality, exact q=29 hard prime-square dimensions, and replay dimensions. Same-pair inversion classes, ideal gcds/norms, cubic integrality, q-stripping, embedding valuations, nonsplit content intersections, split support bounds, and actual resultant bridges remain unformalized. Local verification: PASS standalone Python replay (4096 elementary inequalities and 5 actual harmonic rows including q=29,p=10093,33641 false-positive exclusions); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. No Target/Result/graph/route/status/verifier changes. No priority claim beyond reviewed PR summaries and full #341 argument. No universal bound on I0, no exclusion of D=1, no universal nonsquareness. The fixed-local and spectral barriers remain.

First mathematical obligation: bound the prime-to-q split part and the content-limited nonsplit part of I0 at the necessary scale, or find a different fixed-harmonic obstruction; separately handle D=1. First formal obligation: compile elementary lemma, then prove the integral ideal gcd and embedding valuation formula in Mathlib, using #341/#340 as explicitly unverified dependencies until checked.

Replay:
    python3 Yamamura/Research/check_aligned_collision_index.py
    lake exe cache get
    lake env lean Yamamura/Research/AlignedCollisionIndex.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## Lean verification status

`Yamamura.Research.AlignedCollisionIndex` now compiles under Lean 4.36 and is kernel-checked: the four-min valuation inequality `min(a+b)(c+d) ≤ min a c + min a d + min b c + min b d` for one inversion-class pair, hard prime-square dimensions, and replay dimensions. Registered as graph node `aligned-collision-input`. The ideal gcd construction, embedding-valuation bridge `v_p(I0) ≥ min(f⁺v_p(U), f⁺v_p(V))`, and nonsplit/split divisibility `D_ns³ ∣ gcd(I0, G³)` remain unformalized.
