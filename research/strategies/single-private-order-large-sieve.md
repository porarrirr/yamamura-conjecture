# Square-multiplier averaging and a common-cofactor large sieve

Refs #1 (target/exploration), #151, #194, #209, #214. Scope: https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7541773155. Primary role: mathematical research. Candidate proof, not a kernel-checked theorem. No Target, Result, proof-graph or route changes. Compared with #209, the local estimate needs only one large prime-order factor, and grouping primes by their complementary cofactor makes the arithmetic large sieve applicable.

## Claim

Write D_n=disc(F_n), and let E(Y) count odd positive s<=Y such that D_(s^2) is a rational square. Unconditionally, the following proof candidate gives

    E(Y) << sqrt(Y) exp(C sqrt(log Y loglog Y))

for an absolute C and sufficiently large Y. In fact, for any real interval J of length H with 1<=H<=Y/20 contained in [Y,21Y/20], the number of odd s in J lacking a nonsingular second-band witness is

    << sqrt(H) exp(C sqrt(log Y loglog Y)).

Thus the number of square degrees n<=X not resolved by these witnesses is O_epsilon(X^(1/4+epsilon)) for every epsilon>0. This is not pointwise coverage and does not give an effective finite cutoff for all exceptions.

## 1. Local bridge including ramification

For n=s^2 with s odd and p>3 prime, suppose e>=1 and 2p^e<=n<3p^e. Put q=p^e, G_n=F_n'=1+X+...+X^(n-1). The polynomial qF_n is p-integral, and its reduction is (X+X^2/2)^q: precisely the k=q,2q terms have maximal p-valuation. By multiplicativity of the resultant with monic G_n, its reduction is

    Res(G_n,qF_n) = 2^(-(n-1)) (1+2^n)/3 mod p.

Indeed the Frobenius exponent q is the identity on F_p, G_n(0)=1, and G_n(-2)=(1+2^n)/3. This argument uses multiplication norms and does not require distinct roots of G_n. Since D_n=n q^(-(n-1)) Res(G_n,qF_n) and both external factors are squares, a negative Legendre symbol chi_p(3(1+2^n)) proves nonsquareness even if p|s. Zeros are failures for this sufficient criterion, not negative signs.

## 2. New one-prime-factor averaging lemma

Let p>3 be prime, Q odd prime dividing ord_p(2) exactly once, b=ord_p(2)/Q, and h,g the complementary CRT components of 2, of respective orders Q and b. For any fixed s0 mod b,

    2^(s^2) = u h^(x^2),   u=g^(s0^2), x=s mod Q.

In fact the estimate below is uniform in every u in F_p^*. Let chi be the quadratic character with chi(0)=0. Set f(t)=chi(3(1+u h^t)) for t mod Q. For an integer R>=1 with R<Q and R^2<p, define

    A(t) = (1/R) sum_(a=1..R) f(a^2 t).

For a nonzero a mod Q the map x -> ax permutes F_Q. Consequently

    (1/Q) sum_x f(x^2) = (1/Q) sum_x A(x^2).

For distinct a,d in [1,R], the two polynomials 1+u X^(a^2), 1+u X^(d^2) are separable, have no root zero, and have different degrees. Their product has at least one nonzero simple root (a root of the larger-degree polynomial absent from the smaller one). In particular it is not a square. Expand the indicator of the order-Q subgroup in F_p^* as the average of the multiplicative characters trivial on that subgroup. For each twist write it as a power of a primitive character of F_p^*. The quadratic character of the product contributes exponent (p-1)/2 at the simple nonzero root, which is not divisible by p-1; the twist at X=0 cannot cancel this exponent. Thus the ordinary Weil multiplicative character bound applies to every twist (when the trivial twist is extended to F_p remove its value at zero if necessary). The total number of distinct roots including zero is <=a^2+d^2+1. We obtain the conservative bound

    |sum_(t mod Q) f(a^2 t) f(d^2 t)| <= (2R^2+1) sqrt(p)+1 = B_R.

Here the factor 3 disappears on multiplying two characters, including at zero. The diagonal terms are <=Q. Expanding the square,

    (1/Q) sum_t A(t)^2 <= 1/R + B_R/Q.

Every t has at most two square roots mod Q, so pulling back this nonnegative second moment costs at most a factor 2. Cauchy-Schwarz gives

    |(1/Q) sum_x f(x^2)| <= sqrt(2/R + 2B_R/Q).

Also the equation u h^(x^2)=-1 has at most two solutions in x, since h has order Q. Therefore the fraction of x with f(x^2)>=0 (including zero) is <=

    1/2 + (1/2) sqrt(2/R + 2B_R/Q) + 1/Q.

In particular with R=32 and Q>p^0.55, this fraction is at most 2/3 for sufficiently large p, uniformly in u. Alternatively R=floor((Q/sqrt(p))^(1/3)) for large p gives bias O((sqrt(p)/Q)^(1/6)). This removes the need for the second private order factor and the Kummer splitting estimate in #209.

Analytic input: the standard Weil bound for a nontrivial multiplicative character of order m and a polynomial not a constant times an mth power, in terms of its distinct roots (e.g. Lidl–Niederreiter, Finite Fields, Theorem 5.41). See also https://doi.org/10.1007/s11139-024-00888-5 for the stated version.

## 3. Many large-order primes in the same band

Let L=log Y, e=ceil(sqrt(L/log L)), P=(Y^2/2)^(1/e), alpha=(37/50)^(1/e), h0=(1-alpha)P, I=(alpha P,P]. Then log P is of order sqrt(L log L), 1-alpha is of order 1/e, and e is bounded by a fixed power of log P. For every p in I and s in [Y,21Y/20],

    2p^e <= Y^2 <= s^2 <= 1.1025Y^2 < 3p^e,

since 3p^e>1.11Y^2. Thus every selected p lies in band two simultaneously. The PNT with logarithmic power savings gives (1+o(1))B primes in I, where B=h0/log P.

We detail the large-factor selection, adapting #209 but without an AP restriction. The sum of log(p-1) over primes in I is (1+o(1))B log P.

* For prime powers ell^j<=P^0.49, count p=1 mod ell^j by Bombieri–Vinogradov at both endpoints. Moduli are distinct, and the weighted error is O_A(P/(log P)^A) for arbitrary fixed A (absorb a log P factor). It is o(B log P) since e is polylogarithmic in P. The main term is at most (0.49+o(1))B log P, by sum_(ell^j<=z) log ell/phi(ell^j)=log z+O(1). One may use the weighted psi estimate as an upper bound for the count of primes after dividing by min_(p in I) log p.
* For ell^j>P^0.49 and j>=2, count all multiples of ell^j among integers <=P. For ell<=P^0.245, the geometric tail is O(P^0.51) per ell; for ell>P^0.245, use P sum_(ell>P^0.245) ell^(-2). With logarithmic weights the resulting O(P^0.755 log P) is negligible. (All contributions are nonnegative; overlaps cause no issue for this upper bound.)
* For primes P^0.49<ell<=P^0.55, the interval Brun–Titchmarsh inequality gives a total at most

      (2 log(0.51/0.45)+o(1)) B log P,

  by partial summation of sum log ell/(ell-1) and log(h0/ell)=(1-log ell/log P+o(1))log P uniformly in this range.

Since 1-0.49-2log(0.51/0.45)>0.25, at least (0.25-o(1))B primes have a factor Q>P^0.55 of p-1. Such Q is unique and has multiplicity one. If Q does not divide ord_p(2), that order is at most (p-1)/Q<P^0.45. The number of primes that divide some 2^d-1 for 1<=d<P^0.45 is at most sum_(d<P^0.45) d=O(P^0.9), again o(B). Discard them. At least cB primes remain for an absolute c>0. Every remaining prime satisfies the hypotheses of section 2, including Q>p^0.55.

The inputs here are just classical Bombieri–Vinogradov, Brun–Titchmarsh and the PNT, not GRH and not a power-length short interval prime theorem. The standard BV statement with maximum over endpoints and modulus cutoff sqrt(P)/(log P)^C is given at https://kskedlaya.org/ant/chap-bombieri.html. No uniform-in-A estimate is invoked: e is a fixed power of log P.

## 4. Common-cofactor selection: enabling the large sieve

For each eligible p let t=(p-1)/Q; then 1<=t<P^0.45 and Q is prime. Group the primes by t and let a_t be the bin count. Since sum_t a_t>=cB, the harmonic inequality

    sum_t a_t <= (max_t t*a_t) sum_(1<=t<P^0.45) 1/t

gives a bin with M=a_t >= c' B/(t log P). Define W=P/t. In this bin all Q are distinct (p=tQ+1), Q<=W, Q>P^0.55, and

    M >= c'' W/(e (log P)^2) = W exp(-O(log L)).

Since Q>t and Q odd, Q is coprime to 2t. Also b=ord_p(2)/Q divides t. This last fact, not just distinctness of the Q, is crucial: fix any odd residue c modulo 2t and write s=c+2t j. The complementary exponent u of section 2 is now fixed for every p in the bin, and j -> s mod Q is bijective. Thus for each Q at most 2Q/3 residue classes of j fail to be witnesses, including singular signs. No independence assumption for the actual integers j is made.

## 5. Arithmetic large sieve

Fix J as in the claim. For each c mod 2t, the corresponding j lie in an interval of at most N=ceil(H/(2t))+1 consecutive integers. Use D=floor(sqrt N). If A is the set of j with no witness, it misses at least Q/3 classes for each selected Q. The arithmetic large sieve, with forbidden count omega(Q), gives

    |A| <= (N+D^2)/G(D),
    G(D)=sum_(d<=D) mu(d)^2 prod_(Q|d) omega(Q)/(Q-omega(Q)),

where the sum can be restricted to products of the selected primes. If all classes are forbidden there are no survivors, so assume no zero denominator. This standard form is stated, for example, in Kedlaya's analytic number theory notes, https://kskedlaya.org/ant/chap-largesieve2.html, and follows from the additive large sieve by the multiplicative Fourier weight construction.

Put k=floor(log D/log W). If k>=1, each product of k distinct selected primes is <=D. Every local weight is >=1/2. For large Y we have M>=2k, since W>=P^0.55 and k=O(L/log P)=O(e). Consequently

    G(D) >= 2^(-k) binom(M,k) >= (M/(2k))^k.
    log G(D) >= k log W - O(k log L)
               >= log D - log W - O(k log L)
               >= (1/2) log N - O(sqrt(L log L)).

In particular |A| << sqrt(N) exp(O(sqrt(L log L))). Summing over at most 2t odd-residue bins and using t<=P^0.45=exp(O(sqrt(L log L))) gives the claimed O(sqrt(H) exp(C sqrt(L log L))). If H is smaller than 4tW^2 (including k=0), log H=O(log P) and the trivial bound H+1 gives the same result. For larger H the estimate N=O(H/t) applies. All constants are absolute.

Cover [1,Y] by fixed-ratio blocks [Z,21Z/20], plus a bounded initial interval. The geometric sum of sqrt(Z) exp(C sqrt(log Z loglog Z)) is O(sqrt(Y) exp(C sqrt(log Y loglog Y))). The degree count follows by taking Y=sqrt(X). This improves #209's bound for square roots by a power of Y. It is a candidate proof based on established analytic inputs, not an unconditional formally verified theorem.

## 6. Limits and handoff

The large sieve provides a square-root-sized exceptional set, not absence of exceptional roots. The proof does not solve the fixed target. A possible next route is a structural inverse-large-sieve analysis of the exceptional residues in the common-cofactor bin, or further prime bands that constrain those exceptional sets; a cardinality bound alone cannot yield pointwise coverage. No claim of new finite global coverage.

Companion exact finite checks: Python 3.13.5/SymPy 1.14.0. Local controls used R=8 (not the asymptotic R=32 threshold), 27 cosets, 756 pair sums, 46985 residues, eight selected eligible prime/order pairs from 1312 primes (700 eligible), a CRT pair, and an exact common-cofactor finite large-sieve test. The finite tests do not check analytic estimates in their asymptotic range. The reported local run took 1.49 s and 130660 KiB peak RSS. Standalone script transcribed from local run; fresh checkout replay not run. Lean/lake/elan absent on PATH; git ls-remote failed DNS. Cache/project tests/verifier NOT RUN. First unresolved formal goal: permutation of the square-exponent pullback and moment estimate for a single prime order; then the Weil bound, prime selection, large-sieve inequality and #151/#202 discriminant bridge.

Replay:
    python3 Yamamura/Research/check_single_private_order_sieve.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Do not mark this formal or linked until verified. No changes to the fixed statement or graph.
