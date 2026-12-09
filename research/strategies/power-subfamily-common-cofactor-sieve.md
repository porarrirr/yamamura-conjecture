# Power-subfamily exceptional-root sieve

Refs #1 (target/exploration), #151, #202, #227, #228, #230, #255/#256. Scope: https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7542493915. Primary role: mathematical research. Prose proof candidate, not kernel checked. The analytic inputs and common-cofactor strategy are credited to #228; the new delta is a higher-power pullback and uniformity in the multiplier, not a better overall exceptional exponent for d=1.

## Exact claims

Fix integers d>=1 and B>=1. Put L=log T and S=sqrt(L log L) for sufficiently large T. Uniformly over positive odd integers A with log A <= L^B, and intervals J of length 1<=H<=delta_d T contained in [T,(1+delta_d)T], where delta_d=(21/20)^(1/d)-1, the number of odd integers x in J with no nonsingular negative second-band character for n=A^2 x^(2d) is

    O_(d,B)(sqrt(H) exp(C_(d,B) S)).

In particular the same bound holds for square rational discriminants. For fixed A,d, summing geometric blocks yields E_(A,d)(T)=O_(A,d)(sqrt(T) exp(C_(d,1) S)) for the number of odd positive x<=T with square discriminant. For d>=2, #228 alone gives no nontrivial density estimate in this parameter (its bound evaluated at s=A T^d is T^(d/2+o(1))). This is a new restriction on sparse subfamilies, not a proof that the exceptional set is empty.

### 1. Actual discriminant bridge

As in #151/#228, for n=A^2 x^(2d) odd, p>3, and 2p^e<=n<3p^e, set q=p^e and Q_n=F_n'=1+X+...+X^(n-1). The p-integral qF_n reduces to (X+X^2/2)^q. Therefore Res(Q_n,qF_n) mod p equals 2^(-(n-1)) (1+2^n)/3, by multiplicativity and the monic multiplication norm, including repeated Q_n roots. Since n=1 mod4, disc(F_n)=n q^(-(n-1)) Res(Q_n,qF_n). The external factors are squares. Consequently a negative chi_p(3(1+2^n)) is a true witness, including p|n. A zero is counted as a non-witness.

### 2. Higher-power local averaging

Let Q be an odd prime dividing ord_p(2) exactly once, b=ord_p(2)/Q, with Q>p^0.55. Write 2=g h with g of order b and h of order Q (CRT in the cyclic group). Assume Q does not divide A. Fix any u in F_p^*, and set f(t)=chi_p(3(1+u h^t)) for t in F_Q. Define, for R<Q and R<p,

    M(t) = (1/R) sum_(a=1..R) f(a^(2d)t).

Multiplication x -> a x permutes F_Q, giving

    (1/Q) sum_x f(A^2 x^(2d)) = (1/Q) sum_x M(A^2 x^(2d)).

Each t has at most 2d preimages under x -> A^2 x^(2d), since the polynomial is nonconstant over F_Q. Thus Cauchy-Schwarz bounds the squared absolute value by (2d/Q) sum_t M(t)^2.

For distinct a,c in [1,R], the polynomials 1+u X^(a^(2d)) and 1+u X^(c^(2d)) are separable (p does not divide the exponents), have unequal degrees and all roots nonzero. A root of the larger polynomial missing from the smaller is a simple root of their product. The product is not a square, even over the algebraic closure. Expand the indicator of <h> as the average of multiplicative characters trivial on <h>. Twisting the quadratic character of the product by any such character contributes only a potential additional root at X=0, and cannot cancel the exponent (p-1)/2 at that simple nonzero root in a primitive-character representation. The standard Weil multiplicative character bound (as in #228, section 2) gives

    |sum_t f(a^(2d)t) f(c^(2d)t)| <= B_R=(2R^(2d)+1)sqrt(p)+1.

The diagonal terms are <=Q. It follows that

    |(1/Q) sum_x f(A^2 x^(2d))| <= sqrt(2d/R+2d B_R/Q).

There are at most 2d zeros, since h has exact order Q. Thus the fraction of nonnegative signs, zeros included, is at most

    1/2 + (1/2)sqrt(2d/R+2d B_R/Q) + d/Q.

For fixed d choose R=128d. Uniformly in u,A (Q not dividing A), the fraction is <=2/3 for all sufficiently large p satisfying Q>p^0.55. Indeed 2d/R=1/64, B_R/Q=O_d(p^-0.05), and d/Q tends to zero. The gain is uniform without a multiplicative-character distribution assumption in F_Q. The proof generalizes the square multiplier in #228.

### 3. Common band and uniformity in A

Let N0=A^2 T^(2d) and e=ceil(log(N0/2)/S); let P=(N0/2)^(1/e) and alpha=(37/50)^(1/e). For large T, S/2<=log P<=S, e=O_(d,B)(L^B/S+L/S+1), hence e is at most a fixed power of log P. For all primes p in I=(alpha P,P] and x in J,

    2p^e <= N0 <= A^2 x^(2d) <= (21/20)^2 N0 < 3p^e,

because 3p^e> (111/100) N0. Also p>3 eventually. Thus I is a common second band, even for the allowed growing A.

For clarity, the following is the large-factor selection from #228, section 3, with its uniformity checked for this choice of e. Set h0=(1-alpha)P, V=h0/log P. By PNT with arbitrary fixed logarithmic power savings the interval has (1+o(1))V primes, since h0 is of order P/e. The sum of log(p-1) over these primes is (1+o(1))V log P. Bombieri-Vinogradov with maximum endpoint and arbitrarily fixed logarithmic savings bounds the contribution of prime powers ell^j<=P^0.49 by (0.49+o(1))V log P, using sum log ell/phi(ell^j)=log z+O(1) for ell^j<=z. The contribution of prime powers ell^j>P^0.49, j>=2, is O(P^0.755 log P) by bounding all integer multiples: for ell<=P^0.245 sum the geometric tail, and for larger ell sum P/ell^2. Brun-Titchmarsh on I for P^0.49<ell<=P^0.55 bounds the remaining small-prime contribution by (2 log(0.51/0.45)+o(1))V log P. Since 0.49+2 log(0.51/0.45)<0.75, a fixed positive proportion have a prime factor Q>P^0.55 of p-1. It is unique and occurs once. If Q does not divide ord_p(2), that order is <=P^0.45. Such primes divide the product of 2^j-1 for j<=P^0.45, which has O(P^0.9) distinct prime divisors, negligible versus V. For each Q|A, p=tQ+1 with t<=P^0.45; hence at most O((1+log A)P^0.45) primes are lost by discarding all Q|A, still negligible uniformly in A. This last discard counts possible multiple primes sharing Q. Thus there are >=cV eligible primes.

All o(1) estimates above are uniform for log A<=L^B because e is polylogarithmic in P with a fixed exponent depending only on d,B. No new analytic prime distribution result is assumed. Standard references for BV, BT and large sieve are given in #228; no GRH is used.

### 4. Simultaneous arithmetic sieve

Group eligible p by t=(p-1)/Q <= P^0.45. By the harmonic pigeonhole argument of #228, there is a single bin t with M>=c V/(t log P) primes. Set W=P/t. Their Q are distinct, satisfy P^0.55<Q<=W, and are coprime to 2t. Moreover M >= c' W/(e(log P)^2)=W exp(-O_(d,B)(log L)). The order cofactor b divides t.

Fix a residue c modulo 2t, and write x=c+2t j. Then g^(A^2 x^(2d)) is the constant u=g^(A^2 c^(2d)) for each p in the bin. The map j -> x mod Q is bijective. Section 2 says that at least Q/3 residue classes of j give a true negative second-band character at each Q. This constrains the same integers j at all selected primes, with no independence assumption.

If the j interval has at most N=ceil(H/(2t))+1 integers, the arithmetic large sieve (as in #228, section 5) bounds the survivor count by

    (N+D^2)/G(D),   D=floor(sqrt N),

where G(D) is at least the sum over squarefree products of eligible Q<=D of the product of local forbidden/allowed ratios, each >=1/2. If a local allowed set is empty the claim is immediate. For k=floor(log D/log W)>=1, products of k distinct Q are <=D, and M>=2k for large T (k=O(L/S)). Hence

    G(D) >= 2^-k binom(M,k) >= (M/(2k))^k,
    log G(D) >= log D - log W - O_(d,B)(k log L)
             >= (1/2)log N - O_(d,B)(S).

For H>=4tW^2 we have N=O(H/t), and summing over at most 2t residue classes gives O(sqrt(H) exp(O_(d,B)(S))) since t<=exp(0.45S). If H<4tW^2, then log H=O(S), and H+1 itself is at most sqrt(H) exp(O(S)). This proves the uniform interval estimate. Geometric subdivision for fixed A,d proves the asserted global estimate.

### 5. Genuine sparse and simultaneous consequences

For fixed A,d, the number of odd primes x<=T with square discriminant at n=A^2 x^(2d) is O(T^(1/2+epsilon)); by PNT this is o(pi(T)). The same density-zero assertion holds after restricting to the hard dyadic quarter. Indeed choose k with (7/4)2^k<=A^2 T^(2d)<(7/4)2^(k+1). The complete interval [( (3/2)2^k/A^2)^(1/(2d)), ((7/4)2^k/A^2)^(1/(2d))) lies below T, has length at least c_d T and fixed endpoint ratio (7/6)^(1/(2d)); it contains asymptotically at least a constant times T/log T primes (or T odd integers). Restricting the exceptional count cannot increase it.

More strongly fix D and 0<eta<1/2. For x in [T,(1+delta_D)T], the set of x for which at least one pair (odd A<=T^(1/2-eta), 1<=d<=D) yields a square discriminant at A^2 x^(2d) has cardinality O_(D,eta)(T^(1-eta) exp(C_D S))=o(T/log T). Apply the uniform interval bound and a union bound; for d<=D the chosen interval fits its delta_d, and log A<=L. Consequently almost every odd prime parameter in this interval simultaneously works for all these growing multiplier families. This is a statement about many degrees for a common parameter, not independence of the actual discriminants. It does not assert any particular parameter is good.

### 6. Limits, verification and handoff

#227 handles all odd squares outside the hard quarter. #256 disproves a proposed single marked-factor odd-valuation isolation, and #255's abstract collision model prevents concluding from the listed support congruences alone. This argument avoids both by using actual negative unit characters, but it does not remove the pointwise exceptional set. In particular x=1 or an isolated exceptional root is not excluded. #258's vendored GRH does not automatically give the required pointwise prime distribution for the growing conductor 3(2^n+1). No claim of novelty of the standard Weil or large-sieve results.

Finite algebra controls: hosted V8 execution of the exact function committed in Yamamura/Research/check_power_subfamily_common_cofactor.js passed for 30 primes, 1872 local cases, 64592 pullbacks, 11232 fixed-cofactor CRT checks, 256 zero occurrences. Tests check reindexing, fiber/zero count, second moment inequality and exponent decomposition, not asymptotic prime distribution or Weil. Lean 4.36.0 now contains `Yamamura.Research.PowerSubfamilyCommonCofactor`: kernel-reduced exact finite-control dimensions, zero-scarcity comparisons, power-fiber cardinality controls, and fixed-ratio interval constants. Power-map reindexing, finite-field moments/Weil estimates, prime selection, common-cofactor sieve, simultaneous multiplier argument, and #151 bridge remain unformalized. Local verification: PASS exact Node/V8 checker (30 primes, 1,872 cases, 64,592 pullbacks, 11,232 CRT checks, 256 zero occurrences); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). No graph promotion. First remaining formal obligation: power-map fiber bound and permutation reindexing over ZMod Q for A nonzero and a nonzero; then finite-field moment/Weil and common-cofactor sieve plus the #151 bridge.

Replay:
    node Yamamura/Research/check_power_subfamily_common_cofactor.js
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

First remaining mathematical goal: obtain a pointwise negative unit or odd valuation for every hard-quarter odd square, including exceptional parameters of the above sieve. In particular, a power saving in a sparse family, even jointly in multipliers, is not enough; one must prove impossibility of an isolated survivor or use another global obstruction. No Target, Result, graph, route, toolchain, or verifier changes.
