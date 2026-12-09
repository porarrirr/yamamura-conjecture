# Simultaneous second-band squareclasses on thin power families

Role: mathematical research. Refs #1 (target/exploration), #151/#202/#227/#228, #235–#259. Scope: https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7542547646. This is a prose proof candidate, not Lean-verified. The new delta is a joint, all-pattern local estimate and a common-prime exceptional bound on a sparse parameter family; the prime selection and arithmetic sieve are adaptations of #228, credited below.

## Claim

Fix distinct positive odd integers a_1,...,a_r, an integer h>=1, and assume max(a_i^2)/min(a_i^2)<3/2. Put k=2h and n_i(t)=a_i^2 t^k for positive odd integers t. Fix any sign vector eps in {+1,-1}^r.

For all but
    O_(a,h)(sqrt(T) exp(C_(a,h) sqrt(log T loglog T)))
odd t<=T, there is one odd prime p>3 and one integer e>=1 such that, simultaneously for every i,
    2p^e <= n_i(t) < 3p^e,
    chi_p(3(1+2^(n_i(t)))) = eps_i.
In particular eps=(-1,...,-1) gives a common prime at which every actual rational discriminant is nonsquare. The same bound holds for the intersection of the parameter set with any dyadic quarter condition on any n_i. In the singleton case a_1=1, for fixed h>=2 the possible square discriminants in the family of degrees t^(2h)<=X number O_(h,delta)(X^(1/(4h)+delta)) for every delta>0; #228's bound on all degrees alone gives at best the trivial family-size bound or X^(1/4+delta). The result does not assert an effective bound eliminating all exceptions.

## 1. Bridge to the actual discriminant

Use F_n=1+sum_(j=1)^n X^j/j and G_n=F_n'=1+...+X^(n-1). For odd square n and q=p^e in the second band, the p-integral q F_n reduces to (X+X^2/2)^q. Since G_n is monic, multiplicativity of resultants gives
    Res(G_n,q F_n) = 2^(-(n-1)) (1+2^n)/3 mod p.
Indeed G_n(0)=1, G_n(-2)=(1+2^n)/3 and taking the qth power is the identity in F_p. The exact discriminant is n q^(-(n-1)) Res(G_n,q F_n) since n=1 mod 8; n and q^(n-1) are rational squares. Thus the displayed sign, if nonzero, is the local squareclass unit sign (and valuation parity is even). This is the #151/#228 bridge, also valid for p|n, with no separability assumption on the reduction. A zero sign is not treated as a witness for either prescribed sign.

## 2. New local joint moment estimate

Let Q be a prime factor of ord_p(2) with Q>p^0.55 and multiplicity one, b=ord_p(2)/Q. Write 2=g*v where g has order b and v has order Q, using the coprime CRT decomposition. Fix a residue of t modulo b, and put u=g^(t^k), now fixed. For x=t mod Q,
    2^(a_i^2 t^k) = (u v^(x^k))^(a_i^2).
In fact the following estimates hold uniformly in arbitrary u in F_p^*, regardless of the CRT origin.

For every nonempty index subset I put S=sum_(i=1)^r a_i^2 and
    f_I(z)=prod_(i in I) chi_p(3(1+(u v^z)^(a_i^2))),  z in F_Q.
Choose distinct prime multipliers l_1,...,l_R greater than S and max_i a_i, none equal to Q or p. Define A(z)=R^(-1) sum_j f_I(l_j^k z).
Since multiplication of x by l_j permutes F_Q,
    E_x f_I(x^k)=E_x A(x^k).
Each fiber of x -> x^k has size at most k (including x=0). Consequently
    |E_x f_I(x^k)|^2 <= k E_z |A(z)|^2.

For distinct prime multipliers l,m, the two polynomials whose characters occur in the correlation are
    P_l(X)=prod_(i in I) (1+(u X^(l^k))^(a_i^2)),
    P_m(X)=prod_(i in I) (1+(u X^(m^k))^(a_i^2)).
For sufficiently large p and multipliers of size <p, each binomial is separable. We prove that P_l P_m has a nonzero simple root; the argument does not assume random signs or independent values.

Take the largest a_* in I. If u X^(l^k) is a primitive (2 a_*^2)-th root of unity, its a_*^2-th power is -1, whereas none of the smaller a_i^2-th powers is -1. Thus P_l has at least phi(2 a_*^2) l^k distinct roots that are simple within P_l. A binomial factor of P_m of exponent a_j^2 m^k can meet the maximal binomial factor of P_l in at most
    gcd(a_*^2 l^k,a_j^2 m^k)=gcd(a_*^2,a_j^2)
roots: if a common root exists, ratios of any two common roots are roots of unity of order dividing this gcd. Equality of the exponents' gcd follows because l,m are distinct primes larger than all a_i. The union of such intersections contains at most sum_j gcd(a_*^2,a_j^2)<=S roots. Since l^k>S, at least one of the simple roots of P_l remains simple in the product. This supplies the required nonsquare polynomial, uniformly in u and for EVERY nonempty I. It also handles overlapping roots among binomials; no pairwise coprimality of the a_i is needed.

Expand the indicator of the order-Q subgroup as the average of multiplicative characters trivial on it. The twisted complete character sum of P_l P_m obeys Weil's bound: write the quadratic character and the twist as powers of a primitive character, so at the nonzero simple root the multiplicity of the polynomial inside the primitive character is (p-1)/2, not a multiple of p-1. The twist is a power of X and cannot cancel that multiplicity. The degree of the original two products is at most 2 S max(l,m)^k, hence the number of distinct roots after twisting is at most that number plus one. Removing X=0 costs at most one. With M_R=max_j l_j,
    |sum_(z mod Q) f_I(l^k z) f_I(m^k z)|
      <= (2 S M_R^k+1) sqrt(p)+1 = B_R.
Here the factors 3 cancel from the product of quadratic characters, including at zeros. Diagonal terms are <=Q. Therefore
    |E_x f_I(x^k)| <= sqrt(k/R + k B_R/Q).             (1)

For the asymptotic statement take the first R primes above S (the largest a_i is <=S) and let
    R=floor((Q/sqrt(p))^(1/(2k))).
The elementary prime-counting bounds give M_R=O_a(R log(2R)), hence M_R<p,Q eventually; all required primes are distinct from p,Q. The ratio B_R/Q tends to zero uniformly for Q>p^0.55: its dominant bound is O_(a,h)((Q/sqrt(p))^(-1/2) log^k(2Q/sqrt(p))). Also R tends to infinity. Thus (1) is o_(a,h)(1), uniformly in u and I. A fixed sufficiently large R followed by p->infinity would already suffice.

For any single index, zeros of chi_p(3(1+(u v^(x^k))^(a_i^2))) number at most k for Q>a_i^2: exponentiation by a_i^2 is bijective on the cyclic group of order Q, and the fiber of x^k has at most k elements. Total zero fraction <=rk/Q. Expand the product
    2^(-r) prod_i (1+eps_i f_{ {i} }(x^k)).
It is the indicator of the desired sign vector outside the zero set and lies between 0 and 1 on it. Applying (1) to every nonempty subset gives
    fraction of x with exact sign vector eps = 2^(-r)+o_(a,h)(1).
In particular for p sufficiently large, at least rho=2^(-r-1) of the Q residue classes have the prescribed joint pattern, uniformly in u. This all-pattern statement is stronger than merely proving each marginal sign has positive density. Independence is a conclusion of the moment estimates, not an assumption.

## 3. Find primes in a simultaneous second-band window

Put a_min=min a_i, a_max=max a_i. Choose fixed eta>0 with
    a_max^2(1+eta)^k/a_min^2 < 3/2.
For t in [Y,(1+eta)Y], take
    e=ceil(sqrt(log Y/loglog Y)),
    P=(a_min^2 Y^k/2)^(1/e).
Choose a fixed real alpha_0 satisfying
    2 a_max^2(1+eta)^k/(3 a_min^2) < alpha_0 < 1.
Every prime p in (alpha_0^(1/e) P,P] belongs to the second band for ALL n_i(t) throughout the interval, with the same exponent e. The interval length is asymptotic to (-log alpha_0) P/e, and log P is comparable to sqrt(log Y loglog Y) with constants depending on h.

The prime selection from #228 applies unchanged to this log-length interval. For clarity, its ingredients are:
- The PNT with logarithmic savings gives B asymptotic to interval_length/log P primes.
- Sum log(p-1) over these primes. Prime-power factors <=P^.49 contribute at most (.49+o(1)) B log P by Bombieri–Vinogradov at both endpoints and the standard sum of log ell/phi(ell^j). Higher prime powers >P^.49 contribute o(B log P) by counting multiples (split at ell=P^.245).
- Prime factors P^.49<ell<=P^.55 contribute at most (2 log(.51/.45)+o(1)) B log P by the interval Brun–Titchmarsh inequality and partial summation. Since .49+2log(.51/.45)<.75, a fixed positive fraction of the primes have a factor Q>P^.55 of p-1.
- This Q is unique and has multiplicity one. If Q does not divide ord_p(2), then ord_p(2)<P^.45. At most O(P^.9) distinct primes can divide the product of 2^d-1 for d<P^.45, which is negligible compared with B. Discard those primes.

All analytic inputs are classical unconditional results, as in #228. In particular the window has length P/polylog(P), not a power-length short interval. Neither GRH nor an effective version of Chebotarev is needed.

## 4. Common-cofactor sieve (adaptation of #228)

For each selected prime put c=(p-1)/Q<P^.45. Group by c. The harmonic pigeonhole bound yields a bin containing M >= const B/(c log P) primes. Write W=P/c. Then
    M >= W exp(-O_(a,h)(loglog Y)).
Within this bin the Q are distinct primes, Q<=W, Q>c, and the complementary order b=ord_p(2)/Q divides c for every p.

Fix a residue of the integer parameter t modulo 2c, writing t=t_0+2c j. For every prime in the bin, u=g^(t^k) is fixed as t varies along that progression. Also j -> t mod Q is bijective. Section 2 says that a fraction >=rho of the classes of j modulo Q give the prescribed joint sign vector. A parameter lacking a common witness avoids all those classes at each selected Q.

Let N<=O(Y/c)+2 be the length of the j interval and D=floor(sqrt N) (if N is bounded the trivial estimate suffices). The arithmetic large sieve bounds the number of surviving j by
    (N+D^2)/G(D),
    G(D)=sum_(d<=D) mu(d)^2 prod_(Q|d) omega(Q)/(Q-omega(Q)),
where we restrict to products of selected Q and omega(Q)>=rho Q is the number of forbidden classes. If omega(Q)=Q there are no survivors. All remaining weights are >=rho/(1-rho)>0.
Let j0=floor(log D/log W). If j0>=1, every product of j0 distinct selected Q lies below D. Hence, for M>=2j0 (which holds for large Y),
    G(D) >= (rho/(1-rho))^j0 binom(M,j0)
         >= exp(log D-log W-O_(a,h)(j0 loglog Y)).
Here j0=O_(a,h)(log Y/log P), and log W<=log P. Consequently
    G(D) >= sqrt(N) exp(-O_(a,h)(sqrt(log Y loglog Y))).
If j0=0 then N is at most O(W^2) and the trivial bound N fits the same exceptional bound. Summing over <=2c residue classes costs at most exp(O_(a,h)(sqrt(log Y loglog Y))) since c<P^.45. We obtain
    O_(a,h)(sqrt(Y) exp(C_(a,h) sqrt(log Y loglog Y)))
parameters in the interval lacking the prescribed simultaneous sign vector. A geometric sequence of such intervals up to T gives the same bound with T. For singleton n=t^(2h), put T=X^(1/(2h)). The subpower exponential is absorbed into X^delta for any delta>0.

## 5. Exact hard-quarter common-prime control

Take a_1=31, a_2=33, h=2, t=9. Then n_1=6305121 and n_2=7144929 are both in the third quarter [6291456,7340032) of 2^22. For p=137 and e=3, q=2571353,
    5142706 <= n_i < 7714059,
and 3(1+2^n_i) mod 137 is 83 and 70 respectively. Both Euler characters are -1. Thus the same prime certifies both actual discriminants. This is an exact control of the bridge, not a claim of new finite global coverage. Moreover the ratio 1089/961<7/6, so there are intervals of positive relative length of t in which both degrees are in the hard quarter at once. Their endpoints grow without bound; the exceptional count is sublinear, hence infinitely many such simultaneous hard-quarter certificates follow from the theorem.

## 6. Remaining pointwise obstruction and verification

A bound, however small compared to a family, does not imply that an exceptional parameter is absent. Even exact local equidistribution is not equidistribution of a specific integer t across the degree-dependent prime window. #256's genuine local-square examples remain valid. There is no claim of an all-one actual cyclotomic squareclass obstruction or a new theorem guaranteeing a witness for EVERY hard square. To complete the target one still needs a pointwise argument (possibly for the remaining exceptional parameters) that prevents avoidance of the joint/local forbidden sets; the large sieve only bounds their size. This is the first unresolved mathematical obligation. In particular taking h arbitrarily large with fixed t is not allowed: all estimates here have constants depending on h and the multipliers.

Evidence: hosted V8 exact replay of the committed JS checker passed 180 local cases, 900 multiplier/pullback moment identities, 1080 Walsh sign-pattern comparisons (1062 nonempty), 4500 CRT exponent checks, 54 integer gcd/root-capacity checks, and the two actual hard-quarter certificates at p=137. These do not verify the asymptotic Weil/BV/sieve bounds. Lean 4.36.0 now contains `Yamamura.Research.SimultaneousPowerFamilySieve`: kernel-reduced exact common hard-quarter control squares, exponent-three second-band comparisons at `p=137`, simultaneous negative Euler certificates of residues 83 and 70, and finite-control dimensions. The root-intersection bound, primitive-root uniqueness, pullback/Walsh moments, Weil/BV/large-sieve estimates, and #151 bridge remain unformalized. Local verification: PASS exact V8/Node checker (180 local cases, 900 moment identities, 1080 sign-pattern comparisons, 4,500 CRT checks, 54 root-capacity checks, two hard-quarter certificates); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). First remaining formal goal: root-intersection cardinality at most gcd(M,N), then primitive-root uniqueness in the joint product; next pullback moment and Walsh indicator, standard Weil/BV/large sieve and the #151 bridge. No Target, Result, route, proof graph or verification infrastructure changes.

Replay:
    node Yamamura/Research/check_simultaneous_power_family_sieve.js
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Analytic references: #228 (single-private-order-large-sieve.md); Weil multiplicative character bound (Lidl–Niederreiter, Finite Fields, Thm 5.41); Kedlaya, https://kskedlaya.org/ant/chap-bombieri.html and https://kskedlaya.org/ant/chap-largesieve2.html. Standard PNT and interval Brun–Titchmarsh as in #228. Keep at candidate status pending independent proof review and formalization.

## Concurrent review (#260–#270)

PR #263 appeared during this work and independently proves the singleton thin-power-family bound, with stronger uniformity in A and short intervals; credit #263 for that result. Its simultaneous-multiplier conclusion concerns each multiplier having some witness (potentially different primes/exponents), whereas this note proves every prescribed joint sign pattern on one common prime/exponent by bounding correlations of all subset products. The singleton bound here is an independent derivation, not a novelty claim relative to #263. #260/#262/#264/#266/#267/#268/#270 address actual cyclotomic cancellation and capacity; #261 treats ramified local disks and #265 gives a pointwise GRH conductor obstruction. No claim of overlapping progress there. The distinctive contribution is the joint simple-root lemma, uniform all-pattern character estimate, and common-prime sieve conclusion.
