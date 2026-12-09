# Trace correction of the aligned actual critical collision index

Refs #1 (target/exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7548402153), #253/#301/#305/#307/#310/#311/#312/#318/#322/#325/#328/#337/#339/#340/#341/#342/#345/#346/#348/#353–#356. Primary role: mathematical research. Credit #356, published concurrently, for the aligned ideal construction and its all-depth lower bound. This note concerns the exact excess in that index, not priority over its construction. No universal proof claimed.

## 1. A trace-corrected ideal factorization

Let q be an odd prime, n=q², L=lcm(1,...,n), A(X)=L(1+sum_{j=1}^n X^j/j), U=Res(Phi_q,A), V=Res(Phi_(q²),A). Take y=zeta_(q²), x=y^(qa) for a in (Z/qZ)^*/{±1}, with K=Q(y), E=K^+ and O=O_E. Define the actual values
    alpha=A(x), alpha'=A(x^-1), beta=A(y), beta'=A(y^-1),
    B=alpha alpha', C=beta beta', S=alpha+alpha'-beta-beta', T=B-C,
    P=(alpha-beta)(alpha-beta')(alpha'-beta)(alpha'-beta').
All B,C,S,T,P belong to O. The B and C here are the actual positive real critical products of #341, with norms U and V when taken in their respective conductor fields. In particular they are not auxiliary cyclotomic seed values.

**Theorem.** Put H=(B,C) and I=(P,T), where parentheses mean the sum of principal ideals in O. Then
    P = T² - ST(alpha+alpha') + S² B,
    I=(T,S² B),
    I = H * ((T) H^(-1) + (S)^2).                       (1)
In particular the integral ideal I/H divides (S)^2. The same identity with C instead of B also holds.

Proof: evaluate the monic quadratic with roots beta,beta' at alpha and alpha'. Since alpha satisfies the quadratic with trace alpha+alpha' and constant B, the evaluations are S alpha-T and S alpha'-T. Their product yields the identity. Modulo (T) the identity yields I=(T,S²B). Also H=(T,B). For any prime ideal use normalized nonnegative valuations h=min(v(B),v(C))=min(v(T),v(B)). Write t=v(T), b=v(B), s=v(S). If t=h, both v(I) and h equal t. If t>h, b=h, and v(I)=min(t,2s+h). Thus in all cases
    v(I)=h+min(t-h,2s).                                 (2)
This proves (1) at all prime ideals, including ramified ones, and shows exactly which extra factor occurs. No approximation or independence assumption. At primes where v(B) != v(C), t=h, hence there is no excess. At primes where S is a unit, there is also no excess. If both B and C are units, a spurious collision occurs precisely when both S and T vanish modulo the prime: the two monic quadratics are identical in the residue field. If S is a unit and P,T vanish, the two products really vanish. This distinguishes the fixed zero from nonzero equal critical values.

The trace S is nonzero: at nonidentity nth roots, the actual formula F_n(z)=1+integral_0^1 (1-t^n)z/(1-tz) dt shows the real part strictly increasing in Re(z), since the derivative of Re(z/(1-tz)) in Re(z) is (1-t²)/(1-2t Re(z)+t²)^2. The lower and upper inversion classes are distinct. Moreover the trace A(z)+A(z^-1) is an integral polynomial in z+z^-1 and its derivative vanishes at these critical coordinates (differentiate and use A'=L sum_{k=0}^{n-1} X^k). Hence its difference divided by the cube of the real-coordinate difference is integral by exactly the Taylor argument of #341. This optional cubic normalization changes no valuations away from q.

## 2. Global actual support and full-order content

Let I0 be #356's prime-to-q aligned index; at p!=q its ideal norm components have exactly the same valuations as I in (1), since all real and complex cubic denominators are units. Define H0 as the product over a up to sign of N_E/Q(H), stripped of q factors; define S0 similarly as the product of absolute norms of S, stripped of q factors. At primes p in #341's removed leading-band-one product the actual A is a nonzero monomial modulo p and I is a unit (as in #356), so no further correction is needed. Equation (1) implies the exact integer factorization
    I0 = H0 E0, E0 | S0².
For example H0 divides I0 and I0/gcd(I0,S0²) divides H0. This last quantity is a certified lower bound on actual shared support, not an upper bound. More precisely at every p!=q,
    v_p(H0)=sum_(real lower x, real upper y) min(v_p(B_x),v_p(C_y)).
The identity follows by summing prime-ideal valuations with residue-degree multiplicities over embeddings into an unramified splitting field. Consequently H0=1 iff gcd(U,V)=1 (the actual norms are q-units by #305/#307). With f=f_q^+(p), g=f_(q²)^+(p), grouping Frobenius orbits gives
    v_p(H0) >= min(g v_p(U), f v_p(V)).
Under UV square, put D=sf(U)=sf(V), and for p|D let b=ord_q(p)=ord_(q²)(p), odd by #253/#305 and norm divisibility. Both real residue degrees equal b. The full valuation bound therefore gives
    product_(p|D) p^(b²) | H0 | I0.
This b² bound is a direct strengthening of the displayed b exponent in #356 (credit its all-depth bound). In addition #340 applies to the full subgroup order b, not only a prime divisor: for odd b|q-1 let G_b=gcd(C_(q,b),C_(q²,b)) using the exact actual transversal coefficient contents. For a common odd prime of exact order b, v_p(U)=b v_p(C_(q,b)), v_p(V)=b v_p(C_(q²,b)), so
    v_p(H0) >= b² v_p(G_b).
In particular D_b^(b²) | gcd(H0,G_b^(b²)), where D_b is the product of the primes of D of order exactly b. For b=1 the content is the original norm and the statement remains true but does not give independent compression. This integrates #340 with the trace-corrected actual index, and bounds the full weighted prime mass including repeated valuations. The trace decomposition itself applies also to any pair of distinct odd conductors dividing n, by working in their common real cyclotomic field.

## 3. Cheaper intermediate orbit-wise integer gcd

For each a up to sign let X_a be the norm of the four oriented cubic complex differences and Y_a the norm of the real cubic difference, both taken in E; strip q from the final product and remove the forced band-one factor from Y_a as in #341. The intermediate integer
    J_mid=product_a gcd(|X_a|,|Y_a|)
(with q removed) satisfies I0 | J_mid | gcd(J,Kplus), by taking ideal norms then gcd, or taking gcd before the product. It is weaker than #356 but requires only integer element norms, not ideal arithmetic. The q=29,p=10093 and 33641 controls of #356 already separate the global gcd from J_mid: no common orbit offsets, even though both separate indices have collisions. A further actual control q=11,p=30493, primitive root of order 121 equal to 30009, has common offset class a=3, but the complex collision belongs to inversion pair (22,19), while the real collision belongs to (11,59), where indices denote exponents of the primitive root. Thus p divides J_mid but not I0. This q is outside the hard quarter; it is a structural strictness control, not new solved-degree coverage. For q=29,p=33641>q³ the earlier exclusion also lies in the above-degree region.

## 4. Verification, status, next obligation

Standalone Python/SymPy exact replay: 8928 finite scalar valuation identities, five actual harmonic finite-field rows (including the new q=11 strictness control), and an exact integer ideal-norm check q=3 using the full cyclotomic power integral basis and Hermite normal form. The latter gives H norm 1, I norm 19683, with correction entirely at q, hence not a new prime-to-q example. An initial HNF run at q=5 exceeded the execution time limit and is not claimed as passed; committed replay restricts to q=3. No actual shared odd support example or new finite degree coverage is claimed. Lean 4.36.0 now compiles `Yamamura.Research.TraceCorrectedCollision` with no `sorry`: kernel-checked quadratic cross-resultant identity, exact trace-charge minimum arithmetic, hard q=29 prime-square dimensions, and replay dimensions. Dedekind ideal valuation factorization, fractional-ideal correction quotients, embedding sums, full-order contents, HNF ideal norms, aligned ideal indices, q-adic separation, and actual resultant bridges remain unformalized. Local verification: PASS Python/SymPy exact replay (8,928 finite scalar valuation identities, 5 actual harmonic finite-field rows, q=3 exact ideal norm controls, q=5 HNF comparison where included by the committed checker); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. No Target, Result, proof graph, route, STATUS or verifier modifications. #356 is itself a draft dependency, not a verified global lemma.

This identifies exactly the extraneous trace-supported part of the aligned index. It does not prove a universal small height for H0, nor exclude fully split odd common primes, nor D=1. The #301 conditional GRH lower bound on large common support still needs an actual O(q)-scale upper bound; the trace identity gives no such estimate by itself. The fixed harmonic structure and exact constant 1 are preserved throughout. First formal obligation: compile the elementary identity, then lift to Dedekind ideal valuations and embedding sums. First mathematical obligation: bound H0 using the trace-corrected ideal data, or derive a pointwise private odd valuation; separately exclude D=1. No small-prime search or GRH weight optimization is the main strategy.

Replay:
    python3 Yamamura/Research/check_trace_corrected_collision.py
    lake exe cache get
    lake env lean Yamamura/Research/TraceCorrectedCollision.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## 5. Concurrent review through #368

#360 independently proves the same quadratic resultant identity and the ideal equality (T,P)=(T,S²B), and sharpens the aligned index by replacing the square of the trace difference with its first power. #362 independently proves the exact all-pair minimum valuation formula via orbitwise pencils, and #366 compresses exact common support by relative matching. #359 has the b² weighted divisibility (as also reported by #364); no novelty claim for these overlaps. #356/#358–#365 address aligned variants. #367 adds quadratic-twist controls. #368 gives conditional local single-coordinate rows; none of these PR descriptions establish universal prime-square coverage.

The separate delta here is the exact **factorization of the excess ideal**, rather than the identity or extraction of shared support alone. In particular the same proof gives J/H=((T)H^(-1)+(S)) for #360's linear trace ideal J=(T,SB), with exact excess min(t-h,s) and I/J dividing (S). This provides a precise relation among the actual support, linear-trace and squared-trace indices at every valuation depth. The full-order content formula and intermediate integer-gcd control are complementary. Prefer integration with the strongest existing module, not redundant copies of their results.

Following #364's modular HNF method, reran the checker with D=norm(a) as a known determinant multiple. q=3 and q=5 exact checks passed; q=7 exceeded the 25-second limit and is not in the committed replay. At q=5 both orbits give H norm 1 and I norm 298023223876953125=5^25, so this correction too is entirely ramified. The committed replay now includes q=3,5. No new prime-to-q strict excess example is claimed.

## Lean verification status

`Yamamura.Research.TraceCorrectedCollision` now compiles under Lean 4.36 and is kernel-checked: the quadratic cross-resultant identity and the exact trace-charge excess formula `min t (2s+b) = min t b + min(t − min t b) (2s)` (the numerical core of `min(v(T)−v(H), 2v(S))`). Registered as graph node `trace-corrected-collision-input`. Dedekind ideal valuation factorization, the embedding sum, and exact ideal factorization `I = H·((T)H⁻¹+(S)²)` remain unformalized.
