# Near-square-root exceptional bound in polylogarithmic Band-2 windows

Refs #1 (exploration, [scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7556635514)), #228 (large sieve/common cofactor), #278 (centered squarefree products), #392 (actual discriminant bridge), #452/#454/#456 (growing side modulus). Paper candidate, no changes to Target, Result, graph, route or CI. This uses the common-cofactor route, rather than full-pool CRT or a claim of independence of signs on the actual interval. The new range is **polylogarithmically short parameter intervals, with arbitrary moving congruences on the scale of the number of eligible inputs**, and allows many witnesses even after excluding an input-independent set of prime divisors.

## Statement

Fix D>=0 and a fixed affine root f(t)=ut+v with integers u>0,v. Use f(t)=t for ordinary odd square roots. Let 0<H<=T/25, B a positive even integer, and a a class modulo B for which f(a) is odd (not necessarily reduced). Put V=H/B and assume V >= (log T)^D0, for an absolute sufficiently large D0; for definiteness 10^5 suffices for the scale and k>=1 conditions below. Put
```
lambda = max(2048 loglog T, sqrt(log V loglog T)).
```
Uniformly for positive C<=H^D, the number of t in [T,T+H] with t=a mod B which have fewer than floor(exp(lambda/3)) distinct nonsingular Band-2 witnesses p not dividing C for disc(F_(f(t)^2)) is
```
O_(D,f)(sqrt(V) exp(O(lambda))).
```
The inner absolute constant need not be effective. In particular for each fixed epsilon>0 there is D_epsilon such that V >= (log T)^D_epsilon gives O_(epsilon,D,f)(V^(1/2+epsilon)) exceptions. This applies even for H a fixed sufficiently large power of log T. For prime t in reduced classes the same absolute bound holds by inclusion; there is no assertion of a lower count of prime inputs. For H short but growing faster than any fixed power of log T the factor exp(O(lambda)) is V^o(1). For example, taking epsilon=1/4, once each side progression contains at least a sufficiently high fixed power of log T parameters, every such interval contains a parameter with the asserted many witnesses. This is a bound on gaps between successes inside the progression, not nonsquareness at a prescribed parameter.

## 1. A common band with enough large factors in a genuinely short prime window

Let e=ceil(log(f(T)^2/2)/lambda), P=(f(T)^2/2)^(1/e), and I=((4/5)^(1/e) P,P] of length W. Then log P=(1+o(1))lambda, e>=1, and log e<=loglog T+O_f(1). For large T, W is asymptotic to log(5/4) P/e and is >=P^.999 by lambda>=2048 loglog T. The whole parameter interval satisfies 2p^e<=f(t)^2<3p^e for every p in I. The lower bound follows from f(T)^2=2P^e. For the upper bound f(t)/f(T)<=1+1/25+o(1), whose square is <6/5, whereas 3p^e>(6/5)f(T)^2.

Use [Perelli–Pintz–Salerno, Theorem, pp. 529–530](https://www.numdam.org/article/ASNSP_1984_4_11_4_529_0.pdf) with theta=.9985 and a level exponent strictly between .498 and .4985. Its error summed over q<=P^.498 is O_A(W/(log P)^A) on I for any fixed A. For an explicit reduction to a fixed short-interval exponent, use x comparable to P with I in [x,2x], divide I into segments of length <=x^theta, use the maximal short-interval bound for each including the remainder, and sum O(W/x^theta+1) errors. Here W>>x^theta. Logarithmic factors in the modulus cutoff are harmless because the exponents have strict slack. In particular q=1 gives total log(p-1) weight (1+o(1))W; prime powers versus primes in unmodulated Chebyshev weight incur O(P^.5 log²P).

For the small prime-power contributions log l from each l^j|p-1 with l^j<=P^.498, upper-bound prime weight by the Chebyshev progression estimate; the extra log l in the weighted error can be absorbed by increasing A. The main sum is (.498+o(1))W by the prime reciprocal log-weight sum sum_(l^j<=x) log l/phi(l^j)=log x+O(1). Powers l^j>P^.498, j>=2 contribute O(P^.751 log²P)=o(W) by counting up to P, splitting l at P^.249 and summing geometric tails for each small l and l^(-2) for large l.

For primes l between P^.498 and P^.60, [Montgomery–Vaughan interval Brun–Titchmarsh, Theorem 2](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf) yields, using log W>=.999 log P and prime partial summation, at most
```
(2 log((.999-.498)/(.999-.60))+o(1)) W.
```
The sum of the displayed coefficient and .498 is <.96. The resulting unaccounted weight gives >>W/log P primes p with a (unique, simple) prime factor Q>P^.60 of p-1. If Q does not divide ord_p(2), then p divides some 2^j-1 with j<=P^.40. The product of these integers has O(P^.80) distinct prime factors, negligible here. Discard Q|B: at most O(log B) possible Q, each costing O(P^.40) primes. Discard p|C at cost O_D(log H). Since B<=H<=T and log T <= P^(.001) eventually by the chosen lambda floor, both costs are o(W/log P).

Bin by the complementary factor h=(p-1)/Q, so b=ord_p(2)/Q divides h. The harmonic pigeonhole from #228 gives a bin of size
```
L >> Y/(e (log P)^2),    Y=P/h,    h<=P^.40.
```
Indeed sum_(h<=P^.40) L_h <= (max_h h L_h) sum_(h<=P^.40) 1/h. Within the chosen bin Q are distinct and <=Y, each coprime to Bh since Q>P^.60 and Q does not divide B. The bin and exponent e are common to the entire side progression.

## 2. Freeze the common cofactor without losing the square-root saving in the input length

Partition t=a mod B into g=lcm(B,h)/B<=h classes modulo B g. Each has at most N=ceil(V/g)+1 integer parameters j via t=c+Bg j. Cofactor exponent f(t)^2 mod b is constant and t -> f(t) mod Q is bijective in j for large T, since Q does not divide Bhu. Thus 2^(f(t)^2) factors as u_0 H_0^(f(t)^2 mod Q), with u_0 fixed in F_p^* and H_0 of order Q. The sign chi_p(3(1+u_0 H_0^x²)) is negative on >=Q/5 values of x by the uniform Burgess/Weil pair lemma of #456 §1 (or use the square-multiplier bound of #228 §2). In the pair proof a least nonsquare <=Q^.16 gives two separable factors of distinct degrees, whose product has a nonzero simple root. Subgroup character orthogonality and Weil give Q/4-O(Q^.16 sqrt(p)) double negatives. Exactly one exponent of each nonzero pair is a square; the pair-to-square map is at most two-to-one and each square has two roots. The error is o(Q) for Q>P^.60.

To recall the discriminant bridge: at n=f(t)^2 odd and 2p^e<=n<3p^e, the reduction of p^e F_n is (X+X²/2)^(p^e). Its resultant with the monic derivative G_n=1+...+X^(n-1) reduces to 2^(-(n-1)) (1+2^n)/3, using G_n(0)=1 and G_n(-2)=(1+2^n)/3. The normalization scaling p^(-e(n-1)), the degree factor n and the discriminant sign are rational squares, even if p divides f(t). Therefore a negative character is a genuine local nonsquare; character zero is not counted.

## 3. A robust score for inputs with very few actual witnesses

In one cofactor class let A_i⊂Z/Q_i be its witness set, alpha_i=|A_i|/Q_i>=1/5, and z_i=1-1_(A_i)/alpha_i. These have mean zero and E|z_i|²=1/alpha_i-1<=4. No exact thinning is needed once the cofactor is frozen. For k=floor(log(V/g)/(2 log Y)), use the score
```
S(j) = sum_(U⊂[L], |U|=k) prod_(i∈U) z_i(j mod Q_i).
```
For large T, k>=1 since log V>=10^5 loglog T and log V/log P >= 40, while g<=P^.40. Also k=O(log V/lambda), k<=L and log k=O(loglog T). If j has r hits, averaging a uniform k-subset and expanding the product around 1 shows
```
| S(j)/binom(L,k) - 1 | <= (1+5r/L)^k - 1.
```
For each j-element subset of hits its inclusion probability is (k)_j/(L)_j <= (k/L)^j (the index j here denotes subset size). Thus the difference is bounded by sum_d binom(r,d) (5k/L)^d <= exp(5kr/L)-1. Either this exponential bound or the displayed binomial bound follows by grouping by subset size (the latter uses binom(r,d)*(k)_d/(L)_d = binom(k,d)*(r)_d/(L)_d). If r<=L/(20k), the error is <1/2. Here L/(20k)>=exp(lambda/3) for all sufficiently large T, since log Y>=.60 log P and log(e (log P)^2 k) is <= loglog T + O(loglog P+log k), with total <=O(loglog T) and explicit margin from lambda>=2048 loglog T. More explicitly log e<=loglog T+O(1), 2loglog P<=2loglog T+O(1), and log k<=loglog T+O(1).

Each nonzero Fourier term of a product has reduced denominator exactly prod_(i∈U) Q_i: mean zero removes frequency zero at each local prime and CRT preserves every local nonzero frequency. Distinct subsets have disjoint support. Parseval gives total squared coefficient norm <=4^k binom(L,k). Every denominator is <=Y^k and all distinct reduced fractions have circle spacing >=Y^(-2k). Apply the dual additive large sieve [Montgomery–Vaughan, Theorem 1 and duality](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf) to N consecutive j. Every exceptional j contributes at least binom(L,k)^2/4 to the squared sum. Consequently the exceptional count for this class is
```
<= 4(N+Y^(2k)) 4^k / binom(L,k)
<< (V/g) (O(k e (log P)^2)/Y)^k
<= sqrt(V/g) exp(O(lambda)).
```
For the last line use Y^k > sqrt(V/g)/Y unless equality can be used with >=, and k(log k+log e+2 loglog P)=O(log V loglog T/lambda)=O(lambda). Summing over g classes gives sqrt(V g) exp(O(lambda)); sqrt(g)<=P^.20 is absorbed. This explains why one must use V=H/B before the binomial denominator, not first count all roots and then divide by B. With log V/loglog T>=D_epsilon, exp(O(lambda))<=V^epsilon by taking D_epsilon sufficiently large. The result is a sparse-exception bound, not an assertion that any of the remaining exceptional inputs have a witness.

## Reproduction and remaining obligation

Exact hosted V8 replay: 18 band controls, 107712 cofactor/affine periodicity controls, 116 excluded Q|B cases, 275275 centered CRT orthogonality evaluations, 134 score-bound controls, 2092 exact spacing checks, four rational constant checks. They do not verify the analytic inputs. Lean 4.36.0 now compiles `Yamamura.Research.PolylogBand2Window` with no `sorry`: kernel-checked representative Band-2 windows, coprime CRT period arithmetic, exact frequency spacing, integer interval-mass controls, and replay dimensions. Denominator support of centered CRT products, Fourier support separation, centered large-sieve estimates, short-interval prime distribution, order filtering, and the actual discriminant bridge remain unformalized. PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. Replay:
```
node Yamamura/Research/check_polylog_band2_window.js
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py
```
First formal obligation: establish full Fourier support denominators under centering and CRT, then the rigorous per-class moving-length dual large-sieve bound and the short-BV parameter substitution. The mathematical bottleneck remains a structural or separate local argument that eliminates even one prescribed exceptional degree uniformly.

## Lean verification status

`Yamamura.Research.PolylogBand2Window` now compiles under Lean 4.36 and is kernel-checked: exact representative Band-2 window memberships at roots 37/39 in windows 509/521, coprime CRT period dimensions 5005, reduced frequency spacing, and Brun–Titchmarsh mass constants. Registered as graph node `polylog-band2-window-input`. Denominator support of centered CRT products, short-BV substitution, and per-class sieve remain unformalized.
