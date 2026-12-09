# Ramified critical centers and odd-degree deformation of the complement

Refs #1 (target, exploration), #117/#132/#143/#202/#232/#236/#237/#242/#243/#248/#249, particularly #257 at dbe5ccd25a7eda4341f4a9907783b63e18c682d4. Scope: https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7542494544.
Primary role: mathematical research. Prose candidate; no universal witness claim.

## 1. Pure p-power critical centers are never deep

Let F=1+sum_{k=1}^n X^k/k, D=F'=(X^n-1)/(X-1), n>1, F separable, p odd, v(p)=1, a=v_p(n), delta=1/(p-2). For each nonidentity n-th root of unity z, write A_z=D'(z)/2=n/(2z(z-1)), b_z=v(A_z). Let C be the set of centers with v(F(z))>3b_z+2delta as in #257. The extraction theorem in #257 yields disjoint two-root disks v(X-z)>b_z+delta, with local quadratic coordinate class -F(z)/A_z. We use that candidate theorem as an explicit dependency.

**Theorem 1 (exact ramified pure-layer valuation).** If 1<=j<=a and z has exact order p^j, put f=phi(p^j)=(p-1)p^(j-1), h=v(F(1)). Then

    v(F(z)-F(1)) = a-2j+p/(p-1) =: L_j,
    v(F(z)) = min(h,L_j),
    v_p(N_{Q(z)/Q} F(z)) = f min(h,L_j).

In particular z is not in C. The norm valuation is odd iff h>=a-2j+2.

Proof. Put T=z-1, v(T)=1/f. Integrating D(1+T) exactly gives

    F(1+T)-F(1) = sum_{k=1}^n binom(n,k) T^k/k.

By k binom(n,k)=n binom(n-1,k-1), each term has valuation at least a-2v_p(k)+k/f. If l=v_p(k), this is at least g(l)=a-2l+p^l/f. The successive difference g(l+1)-g(l)=-2+p^(l-j+1) is strictly negative for l<j and strictly positive for l>=j, since p>=3. Thus the unique potential minimum is k=p^j. At that k, v_p(binom(n-1,k-1))=0: its product expression has factors (n-i)/i with v_p(n-i)=v_p(i) for 1<=i<k, as v_p(i)<j<=a. Equality holds, hence the term is the unique minimum and its valuation is L_j. Since L_j is nonintegral and h is an integer (F(1)>0), no cancellation is possible in F(z). All primitive p^j roots have the same valuation, giving the norm statement. The product fL_j=f(a-2j)+p^j is odd whereas fh is even; h>L_j is equivalent to h>=a-2j+2.

Finally b_z=a-1/f. The difference 3b_z+2delta-L_j=2a+2j-3/f+2delta-p/(p-1) is positive: a,j>=1, f>=p-1>=2, and p/(p-1)<=3/2. Thus the pure p-power center cannot be deep. This is an actual norm formula, not a claim about primitive divisors of an auxiliary cyclotomic value.

**Corollary.** Every extracted center z has v(z-1)=0 and b_z=a. Indeed a root of unity reduces to 1 exactly when its order is a power of p. Consequently C is equivalently the set of nonidentity centers with v(F(z))>B:=3a+2delta. This also includes p not dividing n, where a=0.

## 2. Extend complementary permutation stability to p dividing n

**Theorem 2.** For any finite extension K/Q_p, any c in K with v(c)>B such that F+c is separable, its deep centers coincide with C. The complementary geometric root sets of F and F+c are canonically G_K-equivariantly bijective. More precisely, for each complementary root r of F there is exactly one root of F+c satisfying v(r'-r)>a+delta. This root is complementary. The statement includes repeated leading harmonic roots, arbitrary bands and ramification of the centers.

Proof. For any center outside C its original valuation is <=3b_z+2delta<=B, so adding c cannot change that valuation. For a center in C both summands have valuation >B; the deep set is unchanged provided no critical value becomes zero. Accordingly assume F+c separable for now. (Separability is NOT automatic for arbitrary c of this depth: exclude c=-F(z) for z in C. All following applications choose c of strictly smaller valuation than every deep value.)

Let r be an integral complementary root, and select a closest nonidentity center z, t=v(r-z)>=0 maximal among centers. It is finite by separability. If t>b_z+delta, the Taylor dominance of #257 at z forces v(F(z))=b_z+2t>3b_z+2delta, making r extracted, a contradiction. Thus t<=b_z+delta. With d=v(D(r)), factorization of D and maximality of t give

    d <= t + sum_{w != z, w != 1} v(z-w) = t+b_z <= 2a+delta.

Indeed for each other center w, v(r-w)<=v(z-w): for unequal v(z-w),t this follows by the ultrametric equality or inequality, and for equality by the choice of z. The sum is v(D'(z))=b_z.

Write F(r+U)=D(r)U+sum_{j>=2} A_j(r)U^j (constant zero).
As D has integral coefficients, v(j A_j(r))>=0. In addition
v(A_2(r))>=min(b_z,t) by D'(r)-D'(z) divisible by r-z with integral quotient (2 is a unit). Consequently d-v(A_2(r))<=max(t,b_z)<=a+delta.

For u=v(U)>a+delta the linear term strictly dominates all higher terms: for j=2 use the last bound; for j>=3 use (j-2)delta>=v_p(j) (proved in #257), yielding

    (j-1)u-v_p(j) > 2a+delta >= d.

Set U_0=-c/D(r), with v(U_0)>a+delta. Substitute U=U_0Y in F(r+U)+c and divide by c. The polynomial is integral over K(r), and its reduction is 1-Y. Hensel gives exactly one root with Y congruent to 1; every root within the claimed disk must have valuation v(U_0) by linear dominance and reduce to 1 after rescaling. This proves uniqueness over the algebraic closure. All distances from r to critical centers are unchanged, since t<=a+delta, so r' is complementary.

If r is nonintegral, d=(n-1)v(r)<0 by the monic D. The coefficient bound v(A_j(r)) >= (n-j)v(r)-v_p(j) follows from the degree of D and integrality. For u>a+delta the difference from the linear term is at least (j-1)(u-v(r))-v_p(j)>0 (j=2 immediate, j>=3 by the same inequality). The same substitution gives a unique nonintegral root r' of F+c, hence complementary. These disks cannot contain another original root by the strict linear dominance. The inverse construction with -c and F+c applies verbatim, since the derivative and C are unchanged and the Taylor bounds use only the derivative. Hensel uniqueness implies equivariance under G_K. This is a full root-action equivalence, not just a squareclass comparison.

## 3. Odd-degree inertia normalization for every odd square degree

**Theorem 3.** Suppose n is an odd square. For every odd p there is a finite totally ramified extension K/Q_p of odd degree and a square c in K with v(c)>B such that (i) the complementary root action is preserved after restriction to G_K; (ii) the sign on the entire extracted union of F+c is trivial on inertia I_K. Hence the sign of the complement on I_Qp is trivial iff the entire inertia sign of F+c over K is trivial.

If C is nonempty, select an odd positive integer q and integer k with B<2k/q<min_{z in C}v(F(z)). Such rationals are dense. If C is empty choose any such fraction above B. Let pi^q=p, K=Q_p(pi), c=pi^(2k). Eisenstein gives total ramification and odd degree q. The perturbed critical values are nonzero because on C the c term strictly dominates and off C the original term does. Theorem 2 applies.

Using the equivariant pair labels of #257, the sign on the extracted union of F+c is the quadratic character of

    S_c = product_{z in C} (-(F(z)+c)/A_z) in K^*.

Permuting whole two-element blocks is even, so center ramification does not add a block-permutation sign. Each ratio (F(z)+c)/c is congruent to 1 in the maximal ideal of a finite extension. Their G_K-invariant product is a principal unit in K and hence a square since p is odd. Because c is a square, the normalized valuation of S_c has parity q a |C| mod 2 (sign of the exponent does not matter). By Theorem 1 all extracted A_z have valuation a, and a is even for square n. Thus S_c represents an unramified or split quadratic extension of K. Its inertia character is trivial. This does NOT require inertia to fix each center or each pair individually.

Since K is totally ramified of odd degree, I_K has odd index q in I_Qp, so restriction cannot kill a nontrivial quadratic character. Theorem 2 identifies the complementary permutation representations after this restriction, proving the final equivalence. For the original extracted union, the inertia sign is determined by parity of the integer sum over C of v(F(z)), since v(product A_z)=a|C| is even. Thus the original inertia sign is odd precisely when this parity differs from the inertia sign of the deformed polynomial. Both wild inertia signs are automatically trivial for odd p because wild inertia is pro-p. This formulation does not assume independence of the pair splitting fields or of the pair and complement signs.

## 4. Remaining global obligation and failure of a naive inference

The mathematical delta over #257 is (a) an exact pure p-power critical norm formula, excluding all pure p-power centers from deep extraction; (b) equivariant complementary deformation in the ramified case p|n; (c) full extracted-union inertia normalization over odd-degree base change for square degrees also at p|n. It supplies a uniform structural reduction, not a universal odd-inertia witness. Pure-layer odd valuation alone does not force odd global sign: other layers and the complement can cancel. The deformed polynomial is not the original one, so oddness or evenness for it cannot be transferred to F without the extracted-union character. In particular, no local character independence follows merely from deep disks being disjoint. Higher ramification groups at odd p cannot directly contribute odd sign.

To complete Yamamura for the hard quarter one must still show at some degree-dependent odd p that the original deep sign and the complementary sign differ on inertia, or give a separate global argument. Since the quadratic sign extension cannot be everywhere unramified at finite places over Q, this would be sufficient together with #117/#132/#143. It is not proved here, and the exact local squareclass obstruction has not disappeared. The n=49 and n=841 counterexamples in #232/#242/#243 and the actual two-pair cancellation in #236 remain applicable. No newly covered degree claimed.

## 5. Arithmetic controls and handoff

Run python3 Yamamura/Research/check_ramified_critical_deformation.py. Local Python/SymPy 1.14.0 replay of the identical script: PASS, 24 exact rational cyclotomic norm layers, including hard-quarter n=49 and n=441 and positive odd norm valuation at n=21,p=3,j=1. The latter is an odd nonsquare degree, used only to exercise the odd valuation case. The script checks the unique Taylor minimum term by term, exact integer resultants of the scaled polynomial and difference, the norm valuation and the strict deep-threshold exclusion. It does not compute the local Galois action, nor establish Theorems 2–3 computationally.

Lean 4.36.0 now contains `Yamamura.Research.RamifiedCriticalDeformation`: kernel-reduced exact integer norm-valuation rows for pure seven-power centers, totient counts, hard-quarter degree scales, and cyclotomic-layer replay count. The unique Taylor minimum, pure p-power valuation theorem, nearest-center derivative bounds, ramified Hensel bijection, and odd-degree inertia sign restriction remain unformalized. Local verification: PASS exact Python/SymPy checker (24 exact rational cyclotomic norm layers including `n=49,441`); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). No graph edits or formal status promotion. First remaining formal goal: establish the exact pure p-power valuation using the Taylor identity and strict unique minimum; then formalize the nearest-center derivative bounds and Hensel bijection, then the odd-degree sign restriction. Replay on Lean/Mathlib 4.36.0:
    python3 Yamamura/Research/check_ramified_critical_deformation.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py
