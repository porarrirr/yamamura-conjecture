# Quantitative growing-witness sieve in subpower polynomial windows

Refs #1 (target/exploration), #57, #60, #78, #143, #151. Primary role: mathematical research. Candidate mathematical proof, not a kernel-checked theorem. #60 obtains qualitative density for polynomial and prime parameters; #78 gives a quantitative bound for integer square roots in fixed-ratio windows. The new delta is uniform growing multiplicity for general fixed polynomials even in subpower integer windows, and quantitative bounds for prime parameters by counting *unit* CRT classes. No Target, Result, graph or route edits.

## 1. Statement

Fix a nonconstant f in Z[T] of degree d>=1 and positive leading coefficient, integers B>=1 and a such that f(t)=1 mod 4 whenever t=a mod B (one can refine a progression by 4). Fix 0<delta<1. There exist c_f>0, C>0, a sufficiently small fixed c0>0 and a threshold depending on f,B,delta such that uniformly as T tends to infinity and

    exp((log T)^delta) <= H <= c0 T,

the number of integers t in [T,T+H], t=a mod B, for which D_(f(t))=disc(F_(f(t))) lacks at least floor(K/(16d)) distinct odd-prime nonsingular second-band witnesses is at most

    C H/B exp(-c_f K),

where U=loglog H and K=floor(U/(1000 log U)). All exhibited witness primes are <= H^(1/(32K)) and hence <= f(t)^eta eventually for each fixed eta>0.

If gcd(a,B)=1, the corresponding count restricted to prime t is at most

    C H/(phi(B) log H) exp(-c_f K).

No asymptotic prime count in subpower windows is asserted. On fixed-ratio windows, the usual PNT in a fixed reduced progression implies the relative exceptional prime fraction is O(exp(-c_f K)); geometric summation gives O(Y/log Y * exp(-c'_f loglog Y/logloglog Y)) exceptional prime parameters <=Y, and the analogous integer bound without log Y in the denominator. For sufficiently large T every subpower integer window contains a certified degree in the progression, indeed almost every parameter in that window has a growing number of witnesses. This neither bounds gaps between prime-parameter witnesses in subpower windows nor settles a prescribed exceptional degree.

## 2. Exact local criterion and parameters

Let n=f(t)>1, n=1 mod4. Write G_n=1+X+...+X^(n-1). The published resultant identity (Cullinan--Gajek-Leonard, INTEGERS 25 (2025), A39, equation (2)) is D_n=n Res(G_n,F_n). For p>3, p not dividing n, and 2p^e<=n<3p^e, p^e F_n reduces to (X+X^2/2)^(p^e). Since G_n is monic and n odd, its resultant with X is 1 and G_n(-2)=(1+2^n)/3. The normalized discriminant has residue n (1+2^n)/(3*2^(n-1)). The multiplier p^(e(n-1)) and 2^(n-1) are squares, so a sufficient local certificate is

    chi_p(3 n (1+2^n))=-1.

Zero is not a certificate. This is the shared #60/#78/#151 identity.

Choose c0 so that f is increasing and f(T)<=f(t)<=1.1 f(T) in the window for all large T. Put

    e=ceil(32 K log(f(T)/2)/log H),
    P=(f(T)/2)^(1/e), alpha=(4/5)^(1/e), Wp=(1-alpha) P.

Then P^(2K)<=H^(1/16), log P asymptotic to log H/(32K), e>=16K eventually, and log e=O_delta(loglog H)=O_delta(loglog P). Every prime p in [alpha P,P] has 2p^e<=f(t)<3p^e for every t in the window. Indeed p^e lies between 0.4 f(T) and 0.5 f(T). For large T, p>3, so p^e is maximal. The prime-selection window has Wp comparable to P/e and therefore Wp >= P/(log P)^C_delta for a fixed C_delta. This last estimate is why the construction extends to H=exp((log T)^delta) rather than just power-size windows.

## 3. Uniform selection of private prime coordinates

We independently spell out the #78 prime-selection input with the altered window. Let r_1,...,r_K be distinct primes in [K^2,2K^2], guaranteed by PNT for large K. Put m=product r_j^2. Choose reduced a_i modulo m via a_i=1+r_i mod r_i^2 and a_i=2 mod r_j^2 for j!=i. Since log m<=5K log K, m<=(log P)^0.01 for large T (all constants fixed). In particular all r_i eventually avoid B and the leading coefficient of f.

For each i there exists p_i in [alpha P,P] in this class such that its order o_i=ord_(p_i)(2) contains both r_i and a prime Q_i>P^0.55. They occur to exponent one; other private r_j do not divide o_i. The Q_i need not be mutually distinct.

Here are the quantitative reasons. Set W=Wp/phi(m). Siegel-Walfisz at both endpoints gives (1+o(1))W/log P primes in the class and log(p-1) weight (1+o(1))W. The errors are negligible since Wp>=P/(log P)^C_delta and m is polylogarithmic. Split log(p-1) into prime-power divisors q^j, weighted by log q. The primes dividing m contribute o(W) since their exponents are fixed or zero. For q^j<=P^0.49 coprime to m, CRT gives a reduced progression of modulus mq^j<=P^0.495. Bombieri-Vinogradov at both endpoints, choosing the logarithmic saving larger than C_delta+10 and absorbing log q, and prime-power Mertens give total (0.49+o(1))W. For q^j>P^0.49, j>=2, the unrestricted integer count P/q^j+1 gives O(P^0.755 log^2 P)=o(W): split q at P^0.245, sum the geometric tails, and count at most O(P^0.5 log P) distinct powers. For P^0.49<q<=P^0.55, interval Brun-Titchmarsh with modulus mq gives at most

    (2 log(0.51/0.45)+o(1))W < (0.251+o(1))W

by partial summation of prime Mertens, using log(Wp/m)=log P-O_delta(loglog P). Thus a positive absolute fraction of the primes in this class have a Q>P^0.55 dividing p-1. If Q does not divide ord_p(2), then ord_p(2)<=P^0.45 and p divides the product of 2^j-1 for 1<=j<=P^0.45, whose log is O(P^0.90). There are O(P^0.90) such primes, negligible versus W/log P.

For the r_i condition use E=Q(zeta_m,2^(1/r_i)). Its degree N=r_i phi(m): the cyclotomic field is unramified at 2, so the radical polynomial is Eisenstein above 2. The field is Galois and log |disc E|<=N log(2 m r_i) by the relative polynomial discriminant bound and the tower formula. In particular N<=(log P)^0.02 and log |disc E|<=(log P)^0.03. For a prime in the class a_i, the condition 2^((p-1)/r_i)=1 means its Frobenius fixes the radical, since it fixes zeta_(r_i). Exactly one lift of a_i does this; it is central, since it fixes every conjugate radical and the cyclotomic quotient is abelian. Thus the bad primes are in a singleton conjugacy class. Use the effective Murty Chebotarev estimate (1.2) quoted on page 1 of Thorner--Zaman, arXiv:1803.02823v3, https://arxiv.org/pdf/1803.02823 . Its hypothesis log x >> (log D_E)^2/N + N(log N)^2 holds at both endpoints. The error inside the class-size factor is O(P exp(-c sqrt(log P/N)))=o(Wp/log P). The possible real zero term cannot increase the interval main term by more than itself, since d Li(x^beta)/dx=x^(beta-1)/log x <=1/log x. Hence at most (2+o(1))Wp/(r_i phi(m) log P)=o(W/log P) bad primes. Removing all bad sets leaves a prime in each class. All estimates are uniform in i for the chosen e; distinct classes ensure distinct p_i. No GRH or independence of large Q_i is assumed.

## 4. Two-sided moment lemma for general polynomials

Write o_i=r_i Q_i b_i with pairwise coprime factors. Choose exact-order generators g_i,h_i of the r_i and Q_i components of 2 in F_(p_i)^*, respectively, by exponent CRT. Let A_i=F_(r_i) for integer parameters and F_(r_i)^* for prime parameters. The distinct image V_i=f(A_i) has J_i>=|A_i|/d by the polynomial root bound, since the leading coefficient is nonzero modulo r_i. Unlike the square-root case, both signs are needed because chi_(p_i)(f(t)) can depend on t.

Fix a coset c0 <h_i> and omit subscripts. Let

    S(c)=sum_(v in V) chi_p(3(1+c g^v)).

For positive integer k, the average of S(c)^(2k) over this coset is at most

    (2k)^k J^k + J^(2k)(4k+2)(sqrt(p)+1)/Q.

Proof: expand into ordered tuples. At most (2k-1)!! J^k tuples have all multiplicities even, by pairing equal indices, and their contribution is at most one each. Every other tuple has some distinct nonzero linear root with odd multiplicity. Remove even powers, correcting at most 2k zeros. Expand the subgroup indicator by multiplicative-character orthogonality on F_p^*. For each twist by a character trivial on the subgroup, a nonzero odd-multiplicity root has exponent (p-1)/2 in a common primitive character, which the twist at zero cannot cancel. Weil's multiplicative character bound thus gives at most (4k+2)(sqrt(p)+1) in absolute value including the removed-root and zero corrections. Averaging over the twists preserves that bound; divide by Q. All roots g^v are distinct. In particular Markov gives

    fraction{|S|>J/2} <= (8k/J)^k + 4^k(4k+2)(sqrt(p)+1)/Q.

Take k=floor(J/32), eventually k>=J/64. Because r~K^2 and d fixed, this tail is at most

    R=O_f(exp(-c_f K^2)+exp(O(K^2)) P^(-0.05)).

On every remaining c, at most one summand is zero; hence each of the two signs occurs at least J/4-1/2>=J/8 times for large J. Pulling back along f on A_i, the fraction for either sign is at least J/(8 |A_i|)>=1/(8d).

## 5. CRT conditioning, including units and the variable factor f(t)

Put M0=lcm(B, all p_i, all o_i/r_i), L=product r_i, M=M0 L. Each private r_i is coprime to M0 (r_i eventually exceeds prime divisors of B, and each p_j is much larger), and

    M <= B product_i(p_i o_i) <= B P^(2K) <= B H^(1/16).

In the uniform integer residues t mod M satisfying t=a mod B, choose a uniform baseline modulo M0 extending the progression, followed by independent uniform private residues modulo r_i. In the prime case do the same in the unit groups: the baseline is uniform among units extending a mod B, and private coordinates are independently uniform nonzero residues modulo r_i. This is exact CRT counting; no distribution of primes in the growing modulus is needed.

The sign chi_(p_i)(f(t)) is fixed by the baseline because p_i divides M0. Its zero probability is at most d/p_i for integer baselines or d/(p_i-1) for unit baselines, since p_i>B and the leading coefficient is eventually nonzero mod p_i. Write

    2^f(t)=u_i h_i^(f(t) mod Q_i) g_i^(f(t) mod r_i),

with u_i determined by t mod b_i. Conditional on t mod b_i, the residue t mod Q_i is uniform on the whole field or its units, respectively: gcd(Q_i,b_i B)=1, and the CRT marginal remains uniform under unit conditioning. Each value of f(t) mod Q_i has at most d preimages, so the fraction of baselines producing a bad coset point is at most 2d R. This uses only the marginal of Q_i; different Q_i may coincide or divide other orders. A union bound over i shows the bad-baseline fraction is O_f(K R+K/P).

On any good baseline, each independent private coordinate gives the sign opposite to chi_(p_i)(f(t)) with probability at least A=1/(8d), by section 4. Each such occurrence is a genuine nonsingular local witness. Let Z count successes. Conditional on the baseline, E exp(-Z) <= exp(-(1-exp(-1)) A K) by independence. Therefore

    Pr(Z < A K/2) <= exp(-(1/2-exp(-1)) A K).

The overall fraction F of bad classes is O_f(exp(-c'_f K)), since K=O(loglog P) and R has the stated tail. This is a growing multiplicity result, not just a fixed-J estimate.

## 6. Transfer to windows

There are M/B integer residue classes extending a mod B, of which at most F M/B are bad. Each contains at most H/M+1 integer points of the window. Thus at most F H/B+M/B points are bad; the second term is <=H^(1/16) and is absorbed by the first stated bound (using the upper bound on F, not requiring a positive lower bound on F).

For prime parameters in a reduced class, all primes t in the window are coprime to M since M<T eventually. The number of reduced classes extending a mod B is phi(M)/phi(B). Interval Brun-Titchmarsh bounds primes per bad reduced class by 2H/(phi(M) log(H/M)), up to harmless endpoint conventions. Summing over at most F phi(M)/phi(B) classes proves the prime bound since log(H/M) is comparable to log H. This step is essential: merely restricting an integer exceptional count to primes would lose a factor log T and would not prove the quantitative prime fraction.

Choose H=c0 T for global bounds. Cover [sqrt Y,Y] by geometrically spaced windows, on which loglog H/logloglog H is uniformly comparable to its value at Y, and sum their lengths (or lengths/log T). Small parameters t<sqrt Y contribute negligibly. The same cover and ordinary PNT in the fixed progression justify the prime relative-density statement. For subpower windows the integer conclusion follows because H/B tends to infinity and the exceptional fraction tends to zero. We do not invoke PNT in subpower prime windows.

## 7. Exact verification and limitations

Run from repository root:

    node Yamamura/Research/check_quantitative_polynomial_prime_sieve.js

The exact function in the committed source was executed in hosted V8, not a fresh standalone Node checkout. It passed 8 complete coset tables at p=24806759, r=31, Q=400109 (order certified by trial division and exact powers), 3,200,872 coset points, 3,137,195 good-coset two-sided pullback checks, 3,200,868 polynomial-fiber checks, all 8 numerical tail bounds nonvacuous. For t^2 restricted to units, J=15 and 13,993/400,109 bad coset points, versus the proved numerical upper bound 0.832172 at k=1. The cubic 1+t+t^3, unit domain, gives J=20 and 4,729 bad points. Separately 29,568 CRT character comparisons with p=239,419, 384 exact conditional product identities and 280 zero-character rows passed. These finite checks do not prove the analytic estimates. Modular products are within the exact integer range of binary64 for these tests. The first hosted attempt stopped at an undefined console, then the callback version executed in full; the committed source uses console.log for Node.

Lean 4.36.0/lake/elan not installed locally and git ls-remote failed DNS. Lake cache, repository unit tests and scripts/verify.py NOT RUN. First formal goal: for an integer polynomial whose leading coefficient is nonzero mod a prime r, every fiber over F_r has at most d elements, including when restricted to units; then derive the two-sided image-sign pullback and exact CRT marginal/product identities. Analytic obligations are the explicitly stated classical Siegel-Walfisz, Bombieri-Vinogradov, Brun-Titchmarsh, prime Mertens, Murty effective Chebotarev and Weil multiplicative-character bounds; these remain external, not Lean declarations. Next commands:

    node Yamamura/Research/check_quantitative_polynomial_prime_sieve.js
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The remaining decisive target obligation is pointwise nonsquareness for every degree, especially each odd square. Even the subpower-window exceptional upper bound grows without limit, so cannot establish that an individual degree has a witness. The method gives no evidence that a counterexample exists. No formal/linked graph changes.
