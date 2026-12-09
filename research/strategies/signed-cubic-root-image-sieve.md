# Signed polynomial images extend both moving band sieves beyond affine roots

Refs #1 (exploration, [scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7558643844)), #228/#263/#278 (powers and centered large sieve), #452/#454 (polynomial roots with a weaker exceptional rate), #456/#457 (Band 2), #460 (Band 3). Paper candidate. Main delta: every fixed quadratic and cubic root polynomial, not only monomials and affine roots, has enough image inside a large even negative-sign set, uniformly on the actual cofactor baselines. The argument also applies to any fixed power of one of these polynomials.

## Statement

Fix a nonconstant g in Z[X] with deg(g)<=3, a nonzero integer A and a positive integer d, and set f(t)=A*g(t)^d. Replace f by -f if necessary so it is eventually positive. Fix D>=0. For T large, let 0<H<=T/(100 deg(f)), let B be even and a a residue modulo B with f(a) odd, and put V=H/B >= (log T)^100000. Define lambda=max(2048 loglog T,sqrt(log V loglog T)). Take any 1<=C<=H^D.

On [T,T+H] with t=a mod B, fewer than floor(exp(lambda/3)) distinct nonsingular witnesses p not dividing C occur on at most
```
 Band 2: O_(f,D)(V^(1/2) exp(O(lambda))),
 Band 3: O_(f,D)(V^(17/20) exp(O(lambda))).
```
The Band-3 pool is the p=7 mod156 family of #460. The claims refer to the actual discriminant at n=f(t)^2. For any epsilon>0, the factor exp(O(lambda)) is absorbed by V^epsilon if the fixed minimum log power for V is taken sufficiently large. Counts also upper-bound exceptional primes t, in absolute terms only. The conclusions do not imply the absence of a prescribed exceptional t.

## 1. An even negative set of near-half density, uniformly in the baseline

Fix a prime Q>P^(.60) in the selected order and h of order Q. The sign as a function of a root coordinate y is a(v) at v=A² y^(2d), where in Band 2 a(v)=chi_p(3(1+w h^v)); in the inert Band-3 class a(v)=chi_p(N(1-w h^v)/N(1-alpha)), with norm N(w)=3^n nonsquare. These are the actual nonsingular band signs of #392 and #460, respectively. Set
```
G(v)=(1/R) sum_(j=1..R) a(j^(2d) v)
```
for a large fixed R and sufficiently large Q,p. For j nonzero mod Q, y->jy is a permutation, so G and a have the same mean under the pullback v=A² y^(2d). The off-diagonal correlations of a(j^(2d) v) and a(k^(2d) v) are O_(R,d)(sqrt(p)): for Band 2, their defining polynomials 1+w X^(j^(2d)) and 1+w X^(k^(2d)) are separable and have different numbers of nonzero simple roots. Their product has a simple nonzero root, also after any subgroup-character twist supported at zero, so [the Weil bound](https://doi.org/10.1073/pnas.34.5.204) and subgroup-character orthogonality apply. For Band 3 use the exact (p+1)/Q-fold cover of #460 §2 with exponents j^(2d),k^(2d); nonsquare norm ensures two distinct nonzero roots and unequal degrees ensure a surviving simple root. The pullback from the full norm-one group cancels its degree on division. All constants are fixed before letting P grow.

Expanding G squared shows E_v |G(v)|² <=1/R+O_(R,d)(sqrt(p)/Q). Pullback through v=A² y^(2d) has fibers of size at most 2d for sufficiently large Q with Q not dividing A. By Cauchy–Schwarz the pulled-back sign has mean of absolute value at most sqrt(2d/R+o(1)). There are at most 2d zero values in Band 2 and none in this Band-3 class. Thus for large P and R fixed sufficiently large the set W of negative y has
```
W=-W,    |W| >= .48 Q .
```
This avoids assuming randomness of signs on the polynomial image.

## 2. The signed image of every quadratic or cubic

For J=g(F_Q), if |J union (-J)| >= .55 Q, then |W intersect (J union (-J))|>=.03Q. Map each value there to itself if in J, otherwise to its negative. Evenness of W preserves the sign, and each value in J has at most two preimages in this map. Each negative element of J has at least one input preimage. Hence the fraction of x in F_Q with g(x) in W is at least 1/100. Only finitely many Q need be omitted due to a fixed leading coefficient or denominators in an affine depression. The criterion also applies to an arbitrary fixed g with this signed image bound.

* **Affine g:** J is all of F_Q.
* **Depressed quadratic, or depressed cubic with vanishing linear term:** g(x)=a_0 (x+b_0)^e+c_0, e=2 or 3, after excluding finitely many primes and allowing rational coefficients. If c_0=0 identically, absorb the power e into d and the coefficient into A in §1 over F_Q. Its new input coordinate x+b_0 runs uniformly over F_Q; the mean and zero-count bounds give at least .48Q directly. If c_0!=0, for large Q let h_*=gcd(e,Q-1) in {1,2,3}. The image is c_0 plus a scaled subgroup of index h_* together with the vertex. If h_*=1, it is the full field. Otherwise
```
|J|=Q/h_*+O(1),     |J intersect (-J)|=Q/h_*²+O(sqrt(Q)).
```
For the intersection, outside y=±c_0 both subgroup indicators are averages of powers of an order-h_* character evaluated at distinct affine linear factors y−c_0 and −y−c_0 (including the fixed scalars). In each nontrivial term at least one factor has exponent nonzero modulo h_*, so Weil applies. Correct O(1) for the two vertices. Consequently |J union (-J)|=(2/h_*−1/h_*²)Q+O(sqrt(Q)) >= (5/9)Q+O(sqrt(Q)), enough for the stated criterion.
* **Depressed cubic with nonzero linear term:** after affine changes to input and output, count the image of x³+u x, u!=0. Off-diagonal collisions satisfy x²+xy+y²=-u. Including the diagonal, the conic has Q−chi_Q(-3) solutions: summing the quadratic formula in y gives Q+sum_x chi_Q(-3x²-4u)=Q−chi_Q(-3). The last identity also follows by counting factorizations of a nonzero scalar as (v−x)(v+x). At most two points sit on the diagonal. If M_i counts outputs with i distinct preimages, then 2M_2+6M_3=Q+O(1), and M_2<=2 since exactly two distinct roots of a split cubic require a repeated root, hence a critical value. Since sum i M_i=Q, the image size is Q−M_2−2M_3=(2/3)Q+O(1). Scaling and translation of the output preserve the size, so the signed union is larger still.

The sign-based reflection threshold is a real restriction. A shifted pure quartic with Q=1 mod4 has signed-union density 7/16+O(Q^(-1/2)) by the same two-character computation, not more than half. For x^4+1 at Q=101 the image has size 26 and the signed union 48; an even half-density negative set can avoid it. This does not show the actual signs avoid that image or refute any fourth-degree witness theorem. The homogeneous power case worked by §1, not by a generic large-image assertion.

## 3. Insert the local lemma in the two existing sieves

Use the common prime windows and the e selection of #457 §1 / #460 §3 with T replaced inside f by the root value f(T). For large T the upper bound on H gives f(T+H)/f(T)<=exp(1/100)+o(1); its square is <6/5, sufficient for both common bands. We still have log P=(1+o(1))lambda, e=O(log T/lambda), the short-interval BV window, and the same count after removing primes dividing C and order primes dividing B. Any further finite order-prime exclusions in §2 disappear as Q grows.

In the Band-2 common-cofactor bin, condition as in #457 on t modulo lcm(B,h_cofactor). In each resulting parameter class, the argument t runs bijectively modulo Q when its progression parameter runs modulo Q. The baseline sign is therefore negative on at least Q/100 classes by §§1–2. In the Band-3 pool of #460, keep its distinct p+1 order primes and prune cross-period collisions Q_i | p_j−1 before conditioning. For each p_i, conditioning on its cofactor b_i=ord(alpha_i)/Q_i fixes n modulo b_i for any polynomial n=f(t)^2 and leaves t bijective mod Q_i in the progression. Thus the conditional witness proportion is again at least 1/100.

Both centered elementary-symmetric dual large sieves work verbatim with this new lower proportion, replacing 4 or 2 by 99 in the mean square of 1−indicator/proportion, and bounding the score deviation by exp(100kr/L)−1. The replacement contributes exp(O(k)) to the estimates, already absorbed since k=O(log V/lambda)=O(lambda), while L/(400k)>exp(lambda/3) eventually. The Fourier period cutoffs and binomial denominators are untouched. In particular the nonlinear dependence is used **only** in the fixed-baseline local lower bound, not in a claim that polynomial values are jointly uniform mod the selected primes.

## Verification and remaining work

Hosted V8 exact finite controls: {"cubic":172748,"collisions":1948,"shift":11688,"even":16320,"band":480,"multiplier":288,"quarticImage":26,"quarticSigned":48}. They check reflected intersections, the cubic collision conic, actual second-band sign symmetry and the transfer inequality; the Band-3 norm and deck computations are independently replayed in #460. None of the analytic estimates is machine-verified. Replay `node Yamamura/Research/check_signed_cubic_root_images.js`. Node CLI, Lean 4.36, cache, fresh checkout, project tests and verifier NOT RUN. First formal obligation: the two-to-one reflection bound and the cubic conic fiber count; then carry the explicit Weil assumptions to the existing large sieve. Pointwise elimination of the sparse exceptional set remains open.

## Lean verification status

`Yamamura.Research.SignedCubicRootImage` compiles under Lean 4.36 and is kernel-checked: the two-to-one reflection bound `x²=y² → x=±y` in integral domains and the cubic collision-conic fiber identity `x³+ux=y³+uy → x=y ∨ x²+xy+y²+u=0` — the stated first formal obligations, plus conic symmetry and shifted-power reindexing. Registered as graph node `signed-cubic-root-image-input`. Weil correlation bounds, signed-image density, and both large-sieve insertions remain unformalized.
