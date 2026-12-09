# All-degree lifted subgroup budgets for actual prime-square common support

Refs #1 (target/exploration), scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7545201245; #235/#251/#253/#255/#256/#276/#283/#284/#301/#304/#305/#307/#308; concurrent #309–#327. Primary role: mathematical research. Draft candidate, not a complete proof. Credit #311/#322 for stronger q-adic norm expansions, #318/#325/#326/#327 for charge, private-square, scale and signed-valuation constraints. In particular #327 already gives an order-by-order pair-product bound at arbitrary lift depth. The distinct delta below is a single all-orders subgroup, all total degrees (including repetitions and the empty monomial), arbitrary cutoff, and a growing-depth conditional residual-mass bound. The relative norm expansion is an independent check, not a novelty claim.

## 1. Actual norms and an unconditional monomial count

Let q be an odd prime, n=q², L=lcm(1,...,n), R=Res(Phi_q,L F_n), S=Res(Phi_(q²),L F_n). They are positive odd integers coprime to q. Write C={p : v_p(R),v_p(S) both odd}, h=odd part of q-1, and w(p)=v_q(p^(q-1)-1) for p!=q. By #253/#305/#307, every prime dividing S has w(p)>=2. The unramified residue-degree formula gives ord_q(p)|v_p(S); hence for p in C this order divides h. Consequently for m>=2 and p in C with w(p)>=m, p^h=1 mod q^m: raising p^h to the exponent (q-1)/h, a power of two, does not change the q-adic valuation of p^h-1, since p^h=1 mod q. The subgroup H_m={x mod q^m : x^h=1} has exactly h elements by the simple-root Hensel lift from F_q (h divides q-1 and q does not divide h).

**Theorem A.** Let P>=1 be an integer, m>=2, k>=1. Put t=#{p in C : p<=P, w(p)>=m}. Then
    binom(t+k,k) <= h(1+floor((P^k-1)/(2 q^m))).
The same bound holds for odd-valuation support of S alone, independently of R. If P^k<=q^m, the right side is just h. More generally the number of nonnegative exponent vectors (e_p) satisfying product p^e_p<=X is at most h(1+floor((X-1)/(2 q^m))) for X>=1, where the primes used are any finite set of odd primes in H_m.

Proof: take all monomials in the t distinct primes of total exponent <=k, including 1. Their count is binom(t+k,k) by stars and bars, and unique factorization makes their positive integer values distinct. They are odd, <=P^k, and their residues belong to H_m. Two different odd integers in the same class mod q^m differ by a nonzero multiple of 2q^m. Hence each class contains at most 1+floor((P^k-1)/(2q^m)) such integers. This proves both claims; the weighted version simply uses the products bounded by X directly. No primality distribution or RH/GRH is needed.

For P^k<=q^m, t^k/k! <= binom(t+k,k) <=h, so
    sum_{p in C, p<=P, w(p)>=m} log p <= (k! h)^(1/k) log P.
In particular k=2 improves the #327 depth-six bound to the whole subgroup, with no tau(q-1) factor, and counts also the empty and linear monomials. Explicitly t <= floor((sqrt(8h+1)-3)/2). The weighted version implies any r distinct deep primes with product <=q^m must satisfy 2^r<=h, by counting all squarefree products.

## 2. Pointwise residual collision-mass criterion

Assume the RH + Dirichlet GRH hypotheses of #301 for the actual nontrivial common kernel D, and assume at least one actual factor is nonsquare. If RS is square, D=sf(R)=sf(S)>1. By #301's actual Band-1 common-kernel estimate,
    sum_{p in C, p>q²} log p >= c1 q - O(q^(2/3) tau(q-1) log q) - O(1),
where c1=0.292162488880... . Combining with Theorem A gives, for any P>=q² and m>=2, k>=1 with P^k<=q^m,
    sum_{p in C, p>q², (p>P or w(p)<m)} log p
      >= c1 q - O(q^(2/3) tau(q-1) log q) - O(1)
         - (k! h)^(1/k) log P.
The error constants in the first two terms are those of #301, not newly made effective here. This is a pointwise necessary condition on the actual primes of a putative square cancellation, not a density assertion. In particular for fixed k>=2, m=m(q)>=2k with m=o(q^(1-1/k)/log q), P=floor(q^(m/k)), the last term is o(q), since h<=q. For any fixed c<c1, all sufficiently large q satisfying those hypotheses must have residual common odd mass >=c q. The integer cutoff can equivalently be defined as the largest P with P^k<=q^m. This extends #327's fixed m=6 and P=q³ conclusion to growing depths/cutoffs. It suffices conditionally to bound this residual mass below c q, but no such universal upper bound is proved. If D=1, the analytic estimate is inapplicable. No closure of #283's GRH constant gap, which #310/#312 further obstruct by spectral bounds.

## 3. Independent norm-expansion check (credit #311/#322)

For q>=5 work in cyclotomic integer algebras localized at q, H=sum_{i=1}^{q-1}1/i. Wolstenholme's elementary pairing gives H=0 mod q²: pair i,q-i to obtain -q/i² mod q² and use sum of inverse squares zero mod q. Set C(X)=q²F_(q²)(X), r=N_{Q(zeta_q)/Q} C(zeta_q), s=N_{Q(zeta_(q²))/Q} C(zeta_(q²)). Then R=u^(q-1)r, S=u^(q(q-1))s, u=L/q². We independently obtain
    r = 1+(q-1)q²+(q-1)qH+q⁴ binom(q-1,2) mod q⁵,
    s = 1+q³(q-1)-q²H+q³(q-1)H+q⁵/2 mod q⁶,
    S/R^q = s/r^q = 1-2q³H mod q⁶.
In particular S=R^q mod q⁵, and the depth-six ratio has a nonzero fifth digit exactly when H is not zero mod q³. This is already present in #311/#322 (the former goes to depth seven); here is a separate determinant/trace derivation including q=5.

Let eta=zeta_q, z=zeta_(q²) with z^q=eta. Write h_j(Y)=sum_{i=1}^{q-1}Y^i/i^j and h_1=h_0star. For eta, group the nonmultiples of q by residue i. The coefficient A_i=sum_{a=0}^{q-1}1/(i+qa) is q/i-q²(q-1)/(2i²) mod q³, by geometric expansion and sum a²=0 mod q. Thus C(eta)=1+q²+qH+q³ h_1(eta)-q⁴(q-1)h_2(eta)/2 mod q⁵. Every conjugate is 1 mod q². The first elementary symmetric sum of the perturbation gives (q-1)(q²+qH) modulo q⁵, since Tr h_1=-H and Tr h_2=0 mod q; the second gives q⁴ binom(q-1,2). Higher products vanish. This proves the r formula.

For z write C(z)=a+q²B, a=1+q h_1(eta), B=1+sum_{1<=i<q²,q∤i}z^i/i. Relative trace Tr_{E/K} B=q and Tr_{E/K} B² belongs to q O_K, because relative monomial trace is zero unless the exponent is divisible by q, then equals q times a power of eta. Let e2(B) be the second elementary symmetric polynomial of the q relative conjugates. It belongs to q O_K, by 2e2(B)=q²-Tr_{E/K} B². Expanding the relative norm mod q⁶ gives
    1+q²h_1+q³(c2 h_1²+1)+q⁴(c3 h_1³+(q-1)h_1)
       +q⁵(c4 h_1⁴+binom(q-1,2)h_1²+e2(B)/q),
where c2=(q-1)/2, c3=(q-1)(q-2)/6, c4=(q-1)(q-2)(q-3)/24. At q=5 add q⁵h_1⁵; its outer trace vanishes mod q. These follow by expanding a^q+q²a^(q-1)Tr B+q⁴a^(q-2)e2(B), noting the omitted terms divisible by q⁶.

For the outer trace, Tr h_1^j=0 mod q for all j>=1: trace of eta^i is q-1 for q|i and -1 otherwise, and h_1(1)=H=0 mod q. More precisely Tr h_1=-H, Tr h_1²=2H-H², and Tr h_1³=0 mod q²: the sum of the coefficient products 1/(ijk) with i+j+k=0 mod q is zero mod q by simultaneous negation (q odd); subtract H³ in the trace formula. The second elementary symmetric term in h_1 is H²-H=0 mod q². The mixed outer quadratic term at q⁵ vanishes mod q⁶ by the same trace identities. Finally Tr_K(e2(B)/q)=1/2 mod q: projection Tr_{E/K}B²/q evaluated at eta=1 has residue 1, because B's residue-class coefficient sums at 1 other than the constant are multiples of q (each class contains q denominators). Taking Tr_K mod q is minus evaluation at 1. Consequently the surviving outer norm terms are exactly those displayed for s. Raising r to q modulo q⁶ gives 1+q³(q-1)+q²(q-1)H+q⁵/2, so subtraction yields -2q³H modulo q⁶. The scaling powers cancel exactly. No quadratic contradiction follows: all units congruent to 1 mod q are local squares for odd q, and a nonzero odd-order lift character does not determine parity of rational prime exponents.

## 4. Verification and limits

Local exact Python controls passed: seven normalized lower and upper multiplication determinant pairs q=5,7,11,13,17,19,23, individual expansions, relative mod-q⁶ congruence and mod-q⁵ equality (10.92 s, 105812 KiB), and 216 all-order all-degree subgroup budgets with exact product enumeration in small cases. The scripts use actual polynomial norms for the first checks and synthetic subgroup sets for the second; neither is a proof of a universal witness. These checks were run on locally transcribed equivalent scripts; fresh repository checkout not run. Lean 4.36.0 now contains `Yamamura.Research.PrimeSquareAllDegreeBudget`: kernel-reduced odd-part factorizations, recursive binomial monomial counts, representative depth-two subgroup budget comparisons, harmonic digit rows and depth-two divisibility certificates, and finite-control count. Injection of finite prime exponent vectors into integer products, odd-residue class counting, Hensel lifting, determinant norm expansions, and the conditional residual-mass criterion remain unformalized. Local verification: PASS exact Python replay (216 all-order all-degree budgets; seven lower, seven upper, seven ratio and seven mod-q^5 comparisons); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). First remaining formal goal: inject finite prime exponent vectors into integer products, count odd representatives modulo q^m and Hensel-lift the h roots. First unresolved mathematical goal: bound residual large shallow-lift/above-cutoff odd common mass (including fully split primes), or find another degree-dependent witness, and exclude D=1. No target/result/graph/STATUS/route/verifier changes or formal promotion.

Replay:
    python3 Yamamura/Research/check_prime_square_all_degree_budget.py
    python3 Yamamura/Research/check_prime_square_independent_q6.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## Lean monomial injection input

`Yamamura.Research.PrimeSquareAllDegreeBudget` compiled and kernel-replayed clean (controlled certificates). Additionally `Yamamura.Research.MonomialInjectionInput` kernel-checks the first formal goal inputs: single-prime exponent injectivity `p^a = p^b → a = b` via factorization (the unique-factorization input), binomial symmetry `choose(t+k, k) = choose(t+k, t)` (the stars-and-bars index symmetry), and even spacing of odd residues. The full exponent-vector product injection, odd representative counting modulo `q^m`, and Hensel lifting of the `h` roots remain unformalized.
