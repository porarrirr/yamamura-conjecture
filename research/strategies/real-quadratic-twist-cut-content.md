# Real quadratic-extension collision certificates for arbitrary conductor cuts

Refs #1 (scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7548413359), #231/#234/#235/#253–#256/#268/#283/#284/#289–#291/#300/#302/#306/#315/#319/#320/#323/#338/#340/#341/#342/#348; latest metadata through #354. Primary role: mathematical research. Credit #268 for the exact complex scalar-content identity and its all-integer-evaluations counterexample, #341 for the actual real norm representation, #315 for cut rank, #340 for coset content. The new claims below are the real/complex content compression bounds, a quadratic-extension single-evaluation certificate on odd/odd pairs, and the resulting cut constraint. No universal proof or finite coverage advance is claimed.

## 1. Exact real content and compression

For odd n>1, let L=lcm(1,...,n), A=L(1+sum X^j/j), and B(z+z^-1)=A(z)A(z^-1). Write Z_d for the primitive dth roots, X_d for their inverse-pair real coordinates, d>1 dividing n. All A(z) are nonzero since A modulo 2 is a monomial, and R_d=prod_(z in Z_d) A(z)=prod_(x in X_d) B(x) is positive odd. This is the actual norm, not an auxiliary seed.

For distinct d,e (or disjoint nonempty unions of conductor sets), put
    C(U)=prod_(z in Z_d,w in Z_e)(A(z)-U A(w)),
    D(U)=prod_(x in X_d,y in X_e)(B(x)-U B(y)).
Both have integer coefficients by Galois invariance and integrality. Let c and h be their positive coefficient contents. At each p extend v(p)=1 to a splitting field. Write a_z=v(A(z)) and b_w=v(A(w)). Gauss's primitive-polynomial lemma over the valuation ring gives
    v_p(c)=sum_(z,w) min(a_z,b_w),
    v_p(h)=sum_(x,y) min(a_z+a_(z^-1),b_w+b_(w^-1)).
This holds even at p|n (valuations may be fractional). In particular both contents have exactly the common prime support of R_d,R_e.

For four nonnegative real numbers a,b,c',d', set r=min(a+b,c'+d') and t=min(a,c')+min(a,d')+min(b,c')+min(b,d'). Then r<=t<=2r. The lower bound follows twice from min(x,y)+min(x,z)>=min(x,y+z). The upper bound follows from t<=2(a+b) and t<=2(c'+d'). Summing over inverse-pair rectangles proves the exact global divisibility
    h | c | h^2.
Thus h has at most the complex content's logarithmic size and at least half of it, with one quarter the polynomial degree. Both inequalities can be sharp. This is a real norm compression of #268, not the assertion that real and complex ordinary cross-indices are comparable.

## 2. Quadratic extension evaluation at odd/odd collisions

Let u be any negative integer. Define the positive integer
    Q_(d,e)(u)=prod_(x in X_d,y in X_e)(B(x)^2-u B(y)^2).
Equivalently Q=Res_U(D(U),U^2-u); the equality follows by multiplying D(t)D(-t), t^2=u. All factors are positive in the real embedding. This only needs one quadratic norm evaluation, or a mixed resultant of squared real critical-value characteristic polynomials.

For odd p, define f_d=ord_(d/p^v_p(d))(p), with order modulo 1 taken as 1. This is the residue degree of the full cyclotomic field at p, including ramification. If v_p(R_d) is odd then f_d is odd: the ideal norm formula writes v_p(R_d)=f_d sum_P v_P(A(zeta_d)), where the ideal valuations are integers. If both v_p(R_d),v_p(R_e) are odd, the cyclotomic compositum has residue degree lcm(f_d,f_e), also odd, because its prime-to-p conductor is the lcm of the prime-to-p conductors. In fact the following statement needs only both residue degrees odd, not odd norm valuations.

**Theorem.** If f_d,f_e are odd and (u/p)=-1, then
    v_p(Q_(d,e)(u))=2 v_p(h_(d,e)).
Proof: a nonsquare in F_p stays nonsquare in every odd-degree extension. For each pair B(x),B(y) in the local splitting field, unequal valuations imply the valuation of their twisted difference of squares is twice the lesser valuation. For equal valuations divide by B(y)^2: the ratio is a unit and its residue squared cannot equal u. The same equality follows. Summing over pairs proves the formula. Ramification does not affect the residue argument. The identical statement for the complex product prod(A(z)^2-u A(w)^2) has c in place of h.

In particular u=-1 works simultaneously for every p=3 mod 4 at which both columns have odd valuation. This bypasses #268's failure of even all rational integer scalar evaluations at such primes. It does not assert exactness at even residue degree or when u is a square mod p. For any given odd p one may choose a negative u in a nonsquare residue class; the certificate is not a fixed finite universal detector.

The content identity also gives v_p(h)>=min(v_p(R_d),v_p(R_e)) by the same minimum-sum inequality. Thus at every odd/odd crossing with (u/p)=-1,
    v_p(Q_(d,e)(u))>=2 min(v_p(R_d),v_p(R_e))>=2.
This does not rely on collision isolation or tame splitting.

## 3. Arbitrary complementary cuts

For any partition S,T of all d|n,d>1, let N_S=prod R_d and N_T similarly, and Q_ST(u)=prod_(d in S,e in T)Q_(d,e)(u).
Assume the full product is square. At any odd prime p with (u/p)=-1 and v_p(N_S) odd, both blocks have odd total valuation. Let k_S,k_T count their individual odd-valuation columns. Both are positive odd integers, and all k_S*k_T cross pairs satisfy the theorem. Hence
    v_p(Q_ST(u)) >= 2 k_S k_T >= 2.
In particular the square of the product of all primes p with (u/p)=-1 and odd v_p(N_S) divides Q_ST(u). If gcd(u,N_S)=1 and the Jacobi/Kronecker symbol (u/N_S)=-1, there must be such a prime. If the part of N_S supported on Q_ST(u) has positive character, whereas N_S has negative character, then a prime outside Q_ST(u) has odd valuation and negative character and the square hypothesis is impossible. To compute that support part use repeated gcd stripping as in #235/#268. This is a character-filtered exact-depth constraint on the actual all-one valuation matrix, valid for every factorization type of odd square including mixed and ramified conductors. The fixed u=-1 case is simultaneous on all p=3 mod4. It does not assume the complement has known local signs.

Neither a small universal upper bound on Q_ST nor a cut with a guaranteed incompatible character has been proved. In particular #323/#338 neutral inflation and #342 growing-precision escape remain valid; #348 gives selected-block signs, not complementary control. The condition on Q_ST is necessary under global squareness, not sufficient to rule it out.

## 4. Reproducible checks

Python 3 / SymPy 1.14.0: 2401 bounded minimum inequalities, three exact actual norm/characteristic-polynomial/content/twist computations. At n=63,d=3,e=9,p=3, actual norm valuations (4,12), complex/real content valuations (24,12), and complex/real twist valuations (48,24): the upper compression bound is attained at a ramified prime. At n=99,d=3,e=9,p=19, both norm valuations and both content valuations equal 1, both twist valuations equal 2 (actual odd/odd collision). These are outside the target square family and serve only as arithmetic controls.

At hard square n=441,p=883,w=-2, d=441,e=49, #268's complex ratio set covers all 883 field elements while the real ratio set covers exactly 837. There is one complex zero on the first side and none on the second. Both quadratic twists u=-1 are nonzero modulo 883. This strictly removes the all-scalar false positive for the actual fixed harmonic polynomial; the degree is already covered by prior work. No new frontier asserted. An exploratory larger exact resultant scan timed out and is not used in the evidence.

## 5. Verification and handoff

Standalone local Python checker passed. Lean 4.36.0 now compiles `Yamamura.Research.RealQuadraticTwistCut` with no `sorry`: kernel-checked natural minimum compression inequalities, exact hard n=441 dimensions, and replay dimensions. Rational valuations, Gauss content, real/complex inverse-pair content compression, negative quadratic twist specialization, odd residue extensions, character-filtered cuts, actual cyclotomic resultants, and complementary-sign bridges remain unformalized. Local verification: PASS Python/SymPy checker (2,401 minimum inequalities; 3 exact norm/content/twist calculations; n=441,p=883 all-scalar obstruction; ramified n=63 and odd/odd n=99 controls); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 6376 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. Draft per AGENTS.md. No changes to Target/Result/graph/route/status/verifier. First formal goal: compile the elementary inequality module, then extend to rational valuations, prove Gauss content and the odd residue extension twist. First mathematical gap: find a uniform upper bound for the negative-character part of the real twist collision budget, or a provable incompatible cut for every survivor. In particular no claim that all-one image is nonzero for all n.

Replay:
    python3 Yamamura/Research/check_real_quadratic_twist.py
    lake exe cache get
    lake env lean Yamamura/Research/RealQuadraticTwistCut.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## Lean verification status

`Yamamura.Research.RealQuadraticTwistCut` now compiles under Lean 4.36 and is kernel-checked: the inverse-pair compression inequalities `min(a+b)(c+d) ≤ min ac+min ad+min bc+min bd` and `min ac+min ad+min bc+min bd ≤ 2·min(a+b)(c+d)` (the numerical core of `h ∣ c ∣ h²`). Registered as graph node `real-quadratic-twist-input`. Rational valuation extension, Gauss content, the negative quadratic twist exact valuation `v_p(Q_de(u)) = 2v_p(h)`, and the cut bound `2k_Sk_T` remain unformalized.
