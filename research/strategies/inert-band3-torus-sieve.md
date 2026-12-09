# Independent Band-3 moving sieve on the nonsplit norm-one torus

Refs #1 (exploration, [scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7557850677)), #72/#174/#203/#215/#230/#349 (actual third band), #228/#278 (square averaging and centered large sieve), #456/#457 (moving second band). Candidate paper theorem. The new prime pool is defined by a large factor of p+1, not p-1; the p-1 factors that remain in the full exponents must be explicitly accounted for.

## Claim

Fix a positive-slope integer affine map f(t) and D>=0. Take H<=T/25, B positive even, a modulo B with f(a) odd, V=H/B>=(log T)^100000, and 1<=C<=H^D. Put lambda=max(2048 loglog T,sqrt(log V loglog T)). For all but
```
O_(D,f)(V^(17/20) exp(O(lambda)))
```
inputs t in [T,T+H], t=a mod B, the actual discriminant at n=f(t)^2 has at least floor(exp(lambda/3)) distinct nonsingular **Band-3** negative local witnesses from p congruent to 7 modulo 156 with p not dividing C. The absolute bound applies to prime inputs by inclusion. For any fixed epsilon>0 one may absorb the exponential in V^epsilon by requiring V>=(log T)^A for sufficiently large A(epsilon). For ordinary odd roots, #457 and this result together give witnesses in both bands outside the union of their two exceptional sets. They do not show those two sets have empty intersection.

## 1. Actual seed, and why the norm may not be one

In the indicated AP, (3/p)=(-39/p)=-1. Indeed (3/p) is determined modulo 12, and (-39/p)=(p/3)(p/13) by the fundamental discriminants -3 and 13. Take p>13, let alpha,beta=alpha^p be the roots of 2X²+3X+6 in F_(p²), so N(alpha)=3 and N(1-alpha)=11/2. In Band 3, 3p^e<=n<4p^e, the reduction of the integral normalization p^e F_n is (X+X²/2+X³/3)^(p^e). Taking its resultant with the monic G_n gives the ratio N(1-alpha^n)/N(1-alpha) up to a nonzero square: the factor X contributes G_n(0)=1, the cubic leading scalar contributes an even power n-1, and scalar Frobenius acts trivially. The degree n, discriminant sign and normalization are rational squares at odd square n. This gives the actual local sign, including when p divides the square root. Since N(alpha^n)=3^n is nonsquare for every odd n, there are no singular signs anywhere in this AP.

Let Q be a large odd prime divisor of p+1, occurring to exponent one and dividing ord(alpha). Write d=ord(alpha)=Qb; the complementary component gamma_0 and the order-Q component h_0 satisfy alpha=gamma_0 h_0. For any fixed n modulo b, the sign is
```
a(v)=chi_p(N(1-w h_0^v)/N(1-alpha)),   w=gamma_0^n,   v=n mod Q.
```
The norm N(w)=3^n is nonsquare, since N(h_0)=1. This restriction really matters: if N(w)=1, the rational function below has two coincident roots. For example w=1 and any odd-order subgroup, the character of N(1-y) is the constant -chi_p(-1) away from y=1. Indeed y=z² for z in the norm-one subgroup, and N(1-y)=-(z-z^(-1))²; the nonzero z-z^(-1) is trace zero and its square is nonsquare in F_p.

## 2. A subgroup character bound without a torus-character black box

Let U be the order-p+1 norm-one group. In its split coordinate y over the algebraic closure,
```
N(1-w y) = 1+N(w)-w y-w^p/y.
```
Its two roots in the nonzero coordinate are 1/w and w^p, distinct because N(w)!=1. The norm is never zero on U(F_p), since N(w) is nonsquare there. The map z -> (z-alpha)/(z-beta) for z in P^1(F_p), with infinity going to 1, is a bijection onto U(F_p): it is a Möbius map, lands in U, and both sets have p+1 members. The rational expression after substitution belongs to F_p(z), since conjugation exchanges the two torus coordinates y and y^(-1).

Set m=(p+1)/Q. The map y->y^m onto the Q-subgroup has exactly m preimages at each point. For fixed distinct positive A,D with p not dividing AD, compare a(Av)a(Dv). Pull the average back via y->y^m, and divide the sum over P^1(F_p) by m. The two rational factors have 2mA and 2mD distinct nonzero simple roots in the geometric torus coordinate, since p does not divide m. The larger root set has an element absent from the smaller, so the product is not a square. Composing by the Möbius map preserves this property. Its numerator and denominator have degrees O(m(A+D)); multiplying by a denominator square allows use of the usual quadratic [Weil character sum bound](https://doi.org/10.1073/pnas.34.5.204), with O(1) for the point at infinity (there is no denominator pole on the finite rational points). Thus
```
|sum_(v mod Q) a(Av) a(Dv)| << (A+D) sqrt(p).
```
The factor m disappears on division. Bounding directly over F_(p²) instead would give p rather than sqrt(p), which is not enough.

Use the square-multiplier average from #228: for R=32 put A_avg(v)=R^(-1) sum_(j=1..R) a(j² v). Each j is nonzero mod Q eventually, hence averaging a(x²) is unchanged by replacing it with A_avg(x²). Each v has at most two square preimages, so Cauchy–Schwarz and the preceding correlations give
```
|Q^(-1) sum_x a(x²)| <= sqrt(2/R+O(R² sqrt(p)/Q)).
```
For Q>P^.60, p<=P, this implies witness proportion >=1/3 for large P, uniformly on **every** allowed baseline. There are no zero values.

## 3. Common prime interval and private order factors

Use e=ceil(log(f(T)^2/3)/lambda), P=(f(T)^2/3)^(1/e), I=((9/10)^(1/e)P,P] of length W. Then log P=(1+o(1))lambda, W~log(10/9)P/e>=P^.999, and every p in I is in Band 3 for every parameter. Indeed 3p^e<=f(T)^2, 4p^e>(6/5)f(T)^2, and f(T+H)^2<(6/5)f(T)^2.

Apply the short-interval weighted argument of #457 to p+1 in the single class p=7 mod 156. Here are the modifications, so the fixed AP does not cost a factor of phi(156) in the comparison. [Perelli–Pintz–Salerno](https://www.numdam.org/article/ASNSP_1984_4_11_4_529_0.pdf), with theta=.9985 and level strictly between .498 and .4985, applies to lcm(156,q) for q<=P^.498. Tile I by intervals of lengths at most x^theta at x comparable to P, to get O_A(W/log^A P) total error. For q=l^j coprime to 156 there is one reduced combined class from p=-1 mod q and p=7 mod156. The total log(p+1) weight is (1+o(1))W/phi(156). The small q contribute (.498+o(1))W/phi(156) as an upper bound by summing log l/phi(q); primes dividing 156 add only O(W/logP)+o(W), because the compatible main terms for their powers have a convergent geometric sum. Replacing von Mangoldt weight by prime weight in the unmodulated AP incurs O(P^.5 log²P) error. Higher powers q>P^.498 with j>=2 cost O(P^.751 log²P) even without the AP by the small/large-base split at P^.249. For P^.498<l<=P^.60, apply [Montgomery–Vaughan interval Brun–Titchmarsh](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf) with modulus 156l. Partial summation yields at most (2 log(.501/.399)+o(1))W/phi(156) because phi(156l)=phi(156)(l-1). The mass sum is <.96 of the total. Hence >>W/log P primes have Q>P^.60 dividing p+1, unique and simple.

The order filter is algebraic, not an assumption on Artin's conjecture. In characteristic zero let r=alpha/beta; then r+r^(-1)=-5/4 and 4r is integral in the imaginary quadratic field of discriminant -39. Thus r is not a root of unity (otherwise its trace would be integral), and its two conjugates have modulus 1. In an indicated reduction, r^(p+1)=1 and if Q is absent from ord(r), the order is O(P^.40). Every such p divides an integer
```
N_{K/Q}((4r)^j-4^j),    K=Q(sqrt(-39)),    1<=j<=2P^.40.
```
Each is nonzero and its magnitude is at most 4*16^j. The number of possible p is O(P^.80). Since r reduces to alpha^(1-p) and Q is coprime to p-1, Q divides ord(r) iff it divides ord(alpha). Also discard Q|B and p|C, at cost O(P^.40 log B + log C) negligible here.

Choose one p per Q at cost O(P^.40) per Q, leaving >>P^.60/(e log P) pairs. To enforce privacy, direct an edge from each p_j toward p_i when Q_i divides p_j-1 (omit any self-edge). There is at most one outgoing edge, since two Q_i>P^.60 cannot divide p_j-1. Any induced subgraph has an undirected vertex of degree <=2, giving a three-coloring by elimination. Keep its largest color class. Now Q_i cannot divide p_j-1 or p_j+1 for i!=j; the latter follows by uniqueness and deduplication. In particular Q_i divides no other ord(alpha_j). Calling the surviving count L, we still have
```
L >> P^.60/(e log P).
```
Simply assuming private factors from p+1 without this pruning would not justify the Fourier product below.

## 4. Center conditionally; do not freeze all cofactors in the ambient interval

Write t=a+B j with j in at most V+2 consecutive integers. For each i let I_i(j) be the negative-sign indicator, periodic modulo d_i=ord(alpha_i)=Q_i b_i<=P². On fixed j mod b_i its mean mu_i is >=1/3, since the exponent varies as the square of the bijective affine coordinate f(a+Bj) mod Q_i. Define z_i(j)=1-I_i(j)/mu_i(j mod b_i). Then mean zero on each Q_i fiber, with conditional squared mean <=2. The mean-zero property is exactly vanishing of Fourier coefficients at frequencies whose reduced denominator is prime to Q_i.

Let k=floor(log V/(4 log P))>=1. Form S as the sum of products of z_i over k-element subsets U of [L]. For each U its Fourier expansion has reduced denominators divisible by exactly its designated private factors Q_i (among all private factors in the pool). This follows by taking the local frequency mod Q_i in the CRT product: that factor contributes a nonzero local frequency, all other periods contribute zero. Thus different U have disjoint support, and denominators are <=P^(2k). For each U, averaging squared absolute value over the common period first conditions on all cofactors b_i in U, with independent private CRT coordinates; its squared Fourier norm is <=2^k. Consequently S has squared Fourier coefficient norm <=2^k binom(L,k). This uses no equidistribution of actual interval inputs modulo the full pool.

If j has r actual witnesses in the pool, expand S/binom(L,k) around 1. For fixed d hits their inclusion probability in a uniform k-subset is <=(k/L)^d, and each perturbation has absolute value <=3. Therefore
```
|S/binom(L,k)-1|<=exp(3kr/L)-1.
```
For r<exp(lambda/3), this is <1/2 eventually from the lower bound for L and log e+log k=O(loglog T) with ample margin from lambda>=2048 loglog T. Distinct reduced frequencies have circle spacing >=P^(-4k); dual additive large sieve yields at most
```
4(V+2+P^(4k)) 2^k/binom(L,k)
  << V (O(k e log P)/P^.60)^k
  <= V^(17/20) exp(O(lambda))
```
such inputs. Use P^.60k >= V^.15/P^.60 and k log(k e log P)=O(lambda). This quantitatively accounts for the full quadratic-field periods; replacing them by cofactor-free order Q in the spacing bound would be invalid. No condition on the factorization of B remains.

## Reproduction and handoff

Replay `node Yamamura/Research/check_inert_band3_torus.js`. Hosted V8 exact finite controls: {"tor":23800,"fib":3645,"mom":99,"seed":66,"cent":864,"deg":11,"missing":0,"privatePool":7}. These do not verify the asymptotic analytical inputs. Lean 4.36.0 now compiles `Yamamura.Research.InertBand3Torus` with no `sorry`: kernel-checked admissible quadratic-character certificates, large `p+1` factor arithmetic, finite seed-norm arithmetic, and exact replay dimensions. Split-coordinate torus covers, exact uniform deck multiplicity, simple root separation, Weil character-sum input, algebraic order filtration, private period pruning, Fourier support separation, conditional centering, analytic sieve estimates, and the actual discriminant bridge remain unformalized. Local verification: PASS hosted V8 exact finite controls (23,800 torus points, 3,645 deck fibers, 99 correlations, 66 actual Band-3 seed comparisons, 864 conditional centering checks, 11 degenerate-norm controls); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. First remaining Lean obligation: the split-coordinate torus cover, exact uniform multiplicity, and two simple roots for nonsquare norm; then the Fourier support pruning lemma. The open mathematical step is still pointwise existence, particularly whether a prescribed root can escape both this Band-3 family and the Band-2 family.

## Lean verification status

`Yamamura.Research.InertBand3Torus` now compiles under Lean 4.36 and is kernel-checked: exact Euler nonresidue certificates for 3 at the admissible primes 163/631/787/1567 and their mirrored units, large `p+1` factor data — the norm-one torus deck input, and quadratic-seed norm arithmetic. Registered as graph node `inert-band3-torus-input`. Exact cover multiplicity, simple branch points, analytic sieve, and discriminant bridges remain unformalized.
