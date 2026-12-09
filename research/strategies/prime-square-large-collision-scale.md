# Prime-square norm coherence modulo q^5, deeper lift constraints, and large collision scale

Refs #1 (target/exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7544901132), #235/#251/#253/#255/#256/#276/#283/#284/#301/#304/#305/#307/#308; latest #309 reviewed. Primary role: mathematical research. All results concern actual norms. Candidate prose only; no universal closure.

## 1. Higher ramified coherence

Let q>=5 be prime, n=q², L=lcm(1,...,n), u=L/q², A=L F_n, R=Res(Phi_q,A), S=Res(Phi_(q²),A). Both positive odd and q-coprime. By the existing derivative resultant identity their product represents the discriminant squareclass. Put H=sum_(i=1)^(q-1) 1/i in Z_(q). The following strengthens #307's mod-q³ congruences:
    
    R/u^(q-1) = 1+q²(q-1)+q(q-1)H mod q⁴,
    S/u^(q(q-1)) = 1+q³(q-1)-q²H mod q⁵,
    S = R^q mod q⁵.

Proof. Work throughout in localized cyclotomic integer rings; rational congruences descend because the rational localized integers are integrally closed (equivalently use free integral bases containing 1). H=0 mod q² by pairing i and q-i, using sum i^(-2)=0 mod q. Let eta have order q and z order q² with z^q=eta. Set C(X)=q² F_n(X), h(Y)=sum_(i=1)^(q-1) Y^i/i, B(X)=1+sum_(1<=j<q²,q∤j) X^j/j. Thus C(z)=1+qh(eta)+q²B(z). At eta, the q-divisible terms sum to qH; for every 1<=r<q,
    sum_(j=0)^(q-1) 1/(r+qj) = q/r mod q².
Consequently C(eta)=1+q²+qH+q³h(eta) mod q⁴. Products over q-1 conjugates have no cross terms mod q⁴, and Tr(h)=-H. This proves the lower formula.

For the upper formula put K=Q(eta), E=Q(z), a=1+qh(eta). Relative conjugates B_j have sum q, and their sum of squares is divisible by q in the localized K-integer ring: each z^k has relative trace 0 or q eta^(k/q). Hence e_2(B_j)=((sum B_j)²-sum B_j²)/2 is divisible by q. Expanding the relative norm of C(z) modulo q⁵ yields
    N_(E/K) C(z) = a^q + q³ a^(q-1)
      = 1+q²h+q³(1+(q-1)h²/2)
        +q⁴((q-1)(q-2)h³/6+(q-1)h) mod q⁵.
Here e_2 term has factor q⁴ and vanishes; higher elementary symmetric terms also vanish. For q>=5 all displayed denominators are units.

For the outer trace, any polynomial P has Tr(P(eta)) = q sum_(k:q|k) [Y^k]P - P(1). Thus Tr(h^k)=0 mod q for k>=1. In addition Tr(h²)=-H²+q sum_(i=1)^(q-1) 1/(i(q-i))=0 mod q² by sum i^(-2)=0 mod q. Therefore e_2 of the h-conjugates is 0 mod q². In the outer norm of the relative product, the linear contributions mod q⁵ are q² Tr(h)+q³(q-1); the q³ Tr(h²) term and q⁴ traces vanish. The sole possible cross term q⁴ e_2(h) vanishes as well. This gives S/u^(q(q-1))=1+q³(q-1)-q²H mod q⁵. Raising the lower formula to q gives exactly the same residue, since q³ H=0 mod q⁵ and all cross terms of the lower norm's q² perturbation vanish modulo q⁵. This proves coherence.

The calculation uses exact resultants, not equality with auxiliary seeds. It does not assert that R or S is a rational square, or that the q-adic congruence forces global parity.

## 2. A three-digit lift character and a new upper repeated-prime disjunction

Recall from #253/#305/#307: every prime p|S satisfies p^(q-1)=1 mod q² and p!=2,q; valuations of either norm are multiples of B_p=ord_q(p) at such primes. Write S=D'W², R=DT² with canonical positive squarefree kernels. On the subgroup G={x in (Z/q⁵Z)^*: x^(q-1)=1 mod q²}, put
    t(x)=(x^(q-1)-1)/q² mod q³,
    ell(x)=t(x)-q² t(x)²/2 mod q³.
The definition is independent of the representative. It is additive under multiplication: t(xy)=t(x)+t(y)+q² t(x)t(y) mod q³, and substitution cancels the cross term modulo q³. For j=1,2,3, ell(x)=0 mod q^j iff x^(q-1)=1 mod q^(j+2).

Define a=(u^(q-1)-1)/q mod q³ and Lambda=a-q a²/2+q² a³/3 mod q³. From section 1 we get the exact lower-data formula
    ell(S)=(q-1)(Lambda+q(q-1)-H) mod q³.                     (E)
Indeed the q-adic logarithm of u^(q-1), divided by q, is Lambda modulo q³. The contribution to ell(S) from u^(q(q-1)) is (q-1)Lambda, since ell(x)=log(x^(q-1))/q² modulo q³ on G. The other factor is 1+q³(q-1)-q²H modulo q⁵, whose contribution is (q-1)(q(q-1)-H). These truncated logarithms are valid for q>=5: the omitted terms have valuation at least the required modulus, including k=q. Alternatively expand the binomial powers in the definition of t.

**Pointwise theorem.** Suppose disc(F_(q²)) is a square and (E) is nonzero mod q^j for some 1<=j<=3. Then at least one of the following occurs:
(A) a common odd-valuation prime p of R and S has p^(q-1)!=1 mod q^(j+2) (it still lifts modulo q²);
(B) some prime p|S has positive EVEN v_p(S), with v_p(S) ell(p)!=0 mod q^j.
This follows by summing ell(S)=sum v_p(S)ell(p). If (A) fails, every odd exponent in S is common by the square hypothesis and contributes zero; a nonzero even contribution must remain. In (B), v_q(v_p(S))+v_q(ell(p))<j, with ell(p) interpreted modulo q^j. This is an even valuation in the upper norm, not necessarily a prime absent from R. If q is safe and (A) occurs, #308 implies p>q². If B_p is odd then p^v_p(S)>=(2q²+1)^2 in case (B), since p^B_p is odd, 1 mod q², and v_p(S) is a positive even multiple of B_p. For even B_p the weaker p^v>=2q²+1 follows.

An equivalent useful kernel equation is ell(D')+2ell(W)=ell(S). In particular if ell(W)=0 mod q^j and (E) is nonzero, an odd upper valuation at a prime failing the depth-(j+2) lift is forced. No evaluation of the upper resultant is required for the right-hand side. If all common primes satisfy that deeper lift, this is a nonsquare criterion. For j=1 (E) reduces to -lambda_q(u), as expected. Unlike the j=1 test it can give a nonzero constraint even when lambda_q(u)=0: if a=q b modulo q², (E) modulo q² is -q(b-1); e.g. q=5,11 have b=4,7 respectively, nonzero. These are arithmetic controls, not newly solved degrees.

Under the square hypothesis D=D', coherence also implies
    (D^((q-1)/2) T^q)^2 = W² mod q⁵,
hence D^((q-1)/2) T^q = +/- W mod q⁵, because the factors are units and q is odd. The two signs are not prescribed globally. The lower repeated nonlift prime of #307 (when lambda_q(u)!=0) and the upper repeated prime in (B) are necessarily distinct: the former does not lift even modulo q², whereas every upper prime does.

## 3. Above-degree collision-scale bounds

Let h0 be the odd part of q-1, C the set of common odd-valuation primes, and C_> those >q². For every p in C, B_p=ord_q(p) is odd, divides h0 and ord_(q²)(p)=B_p. Let X>=q² and t_B(X) count p in C_> with B_p=B and pB<=X. Unconditionally
    t_B(X) <= phi(B) floor(X/(B q²)).
There are exactly phi(B) residue classes of exact order B modulo q², and each positive representative in (q²,X/B] has the form r+k q², 1<=r<q², 1<=k<=floor(X/(Bq²)). Thus the bound even holds without actual norm divisibility. For Y=X/B>q², the classical Montgomery-Vaughan Brun-Titchmarsh inequality also gives
    t_B(X) <= 2 phi(B) Y/(phi(q²) log(Y/q²)).
Reference: Montgomery and Vaughan, The large sieve, Mathematika 20 (1973), 119–134; formula https://encyclopediaofmath.org/wiki/Brun-Titchmarsh_theorem.
For Y<=q² take t_B=0. Multiplying the minimum of the two bounds by log Y and summing over B|h0 gives an explicit unconditional upper bound on logarithmic mass of all such collisions.

Apply #301's candidate analytic lemma under RH and Dirichlet GRH for the actual nontrivial common squarefree-kernel character. If RS is square but R or S nonsquare, it gives
    sum_(p in C_>) log p >= c1 q-o(q), c1=0.292162488880...
(the subtraction of small support is #301's O(q^(2/3) tau(q-1) log q)). No application is made if both factors are squares.

Put A_h=sum_(B|h0) phi(B)/B <= tau(h0). The elementary count proves, for every fixed c<c1/3 and all sufficiently large q, existence of a common odd-valuation p>q² with
    p B_p > c q³/(A_h log q).                                (P)
Indeed otherwise X=c q³/(A_h log q), log X<=3 log q, and the upper mass is at most 3c q. The contradiction is strict for fixed c. This is a pointwise necessary condition, not a density assertion.

There is a stronger low-order disjunction using the unconditional Brun-Titchmarsh upper bound. Fix 0<=alpha<1 and set A_alpha=sum_(B|h0, B<=q^alpha) phi(B)/B. For every fixed 0<c<c1(1-alpha)/(2(3-alpha)), for sufficiently large q under the same RH/GRH and nontriviality hypotheses, there exists a common odd-valuation p>q² with
    B_p>q^alpha  OR  p B_p > c q³/A_alpha.                    (BT)
Proof: if both fail for all p, X=c q³/A_alpha. A_alpha<=tau(q-1)=q^o(1), so uniformly for B<=q^alpha, Y=X/B>q² and
    log Y/log(Y/q²) <= (3-alpha)/(1-alpha)+o(1).
This follows from log(Y/q²)>= (1-alpha-o(1))log q. The mass upper bound is at most
    2 X/phi(q²) * A_alpha *((3-alpha)/(1-alpha)+o(1))
      = (2c(3-alpha)/(1-alpha)+o(1))q,
contradicting #301. For alpha=0 this says either there is a nonsplit common odd prime above the degree or there is a fully split one p>c q³, for any c<0.048693748... . It removes the log loss in that disjunction, not the #283 GRH conductor gap. Exact finite thresholds could instead be checked from the explicit mass bound and an explicit #301 error bound. No numerical uniform cutoff is asserted here.

Under the square hypothesis and lambda_q(u)!=0 the common primes in (P)/(BT) are also distinct from #307's forced lower private repeated prime. The conditions are compatible with large split primes; neither the size nor the order alternatives is excluded. In particular no density-zero exceptional set is eliminated by itself.

## 4. Why these constraints do not close the pointwise theorem

The lift character has odd order; multiplying by 2 on its target is invertible, so even prime valuations can absorb every aggregate residue. The higher coherence congruence is also compatible with square roots. An abstract model makes the limitation precise, including a natural upper height bound.

For any sufficiently large q>=5, fix the actual residues r0=R mod q⁵, s0=S mod q⁵ (or the lower residue from section 1 and the prescribed upper residue). Both are 1 mod q; s0 is 1 mod q². Let M=q⁵ times the product of primes <=q² other than q. Choose a prime k=1 mod M by Linnik's theorem. Then k> M and log k=O(q²); k≡1 mod every small prime, and log k exceeds the #301 necessary mass lower bound for large q, while k itself exceeds the (P)/(BT) size thresholds. Choose primes t,w in reduced CRT classes: t modulo q⁵ is the unique square root of r0 congruent to 1 mod q, w the unique square root of s0 congruent to 1 mod q (hence w=1 mod q²); both 1 mod the other small primes. Impose t=1 mod k and w=1 mod k*t to make them distinct and apply Linnik again. They have log size O(q²) and exceed q². The model integers R*=k t², S*=k w² have the exact prescribed mod-q⁵ residues, common squarefree kernel k, no small odd support, residue degree one at all their prime divisors modulo q, all upper support lifted modulo q², and fully split deep-lift common support. If lambda_q(u)!=0, t is nonlifting and w has nonzero second lift character, so both forced-repeat constraints hold. All Band-1 quadratic characters of k are +1. Both log heights are O(q²), below the natural actual upper bounds (q-1)log(L(1+H_n)) and q(q-1)log(L(1+H_n)) for large q (log L~q²). Linnik's theorem in the uniform polynomial form: https://mathworld.wolfram.com/LinniksTheorem.html.

One may prescribe any further consistent finite nonsingular quadratic sign rows at primes <=q² (common signs for R,S under the square hypothesis), by CRT choosing k in a matching reduced class at each prime instead of 1, retaining k=1 at Band-1 primes; the Band-1 product still gives log k >> q² by PNT. The square multipliers do not change those signs. This model is NOT a model of the actual resultants, not a refutation of Yamamura, and does not reproduce exact norm heights, higher local singular values, or root equations. It proves only that the aggregate lift congruences, degree/order divisibilities, mass lower bounds, natural upper height and consistent unit signs alone cannot force a contradiction. #255 had a related split-prime model; the new model includes the higher norm congruence and repeated-prime conditions.

## 5. Remaining obligations / verification

To close the requested theorem, for each residual prime q one must prove an actual nonsquare witness, not merely a nontrivial norm factor or an aggregate odd-order congruence. In particular neither (i) both actual kernels equal 1, nor (ii) equal nontrivial actual kernels with the required large collisions and repeated primes is ruled out universally. Need genuine restrictions on simultaneous zeros of A at orders q and q² modulo the eligible large primes, with odd valuation or a different direct witness. The #283 auxiliary conductor constant gap (~5.346) is not resolved; the conditional size cuts assume the #301 analytic mass estimate (including its RH/GRH hypotheses). #308 remains density-only. No final theorem or new degree coverage claimed.

Local Python 3.13.5 / SymPy arithmetic controls PASS: six actual norm pairs through q=19, 864 additive logarithm pairs (three depth checks each), 168 residue class-count controls; 7.32 s / 159520 KiB peak RSS. The committed checker was transcribed from the executed script; fresh checkout not run. These are not verification of the prose proof or analytics. Lean/Lake/Elan unavailable; git ls-remote failed with DNS error. Cache, repository tests and verifier NOT RUN; draft per AGENTS.md. First formal goal: expand relative norm of 1+qh+q²B through degree four, prove trace and e_2 divisibility, then outer norm congruence. The companion Lean file is only the elementary polynomial identity for the additive three-digit character; it is uncompiled and does not establish the norm theorem. Replay:
    python3 Yamamura/Research/check_prime_square_large_collision_scale.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

No Target, Result, proof graph, active route, STATUS, workflows or verifier edits; no formal or linked status promotion.

## 6. Concurrent review through #325 (narrowed novelty)

The initial scope preceded #310–#325. #311 proves a stronger depth-seven relative norm congruence for q>=7, and #322 independently proves the relative congruence mod q^6 for q>=5; credit both. #318 independently gives the lower mod-q^4 normalization, the upper mod-q^4 formula and an orbit-weighted excess-square charge (including deeper nonzero charges when the first Fermat quotient vanishes). The q^5 coherence here is therefore an independent low-depth check, not a priority claim. #325 gives a substantially stronger finite-local CRT/Linnik barrier, including exact prescribed small valuations and arbitrary finite precision; the model in section 4 is only an independent simpler special case. #310/#312 prove stronger spectral barriers to closing #283 by absolute-zero-sum test-function optimization; credit these and do not claim that the GRH gap can be removed by such optimization. #312 also gives six-band collision immunity and #315 studies depth filtration at composite square degrees. Other concurrent PRs address ramified transfer, composite-square block signs or nonsquare-degree analytic/formalization tasks.

The distinct proposed contribution is the above-degree joint prime-size/residue-degree count and the consequent conditional pointwise (P)/(BT) cuts, plus the explicit mod-q^3 additive upper lift logarithm and its depth-wise common-odd-versus-upper-even valuation disjunction as an interface complementary to #318's orbit-weighted excess. No claim of novelty for the overlapping higher coherence or model. Neither the stronger relative congruences nor these scale cuts rule out the high split-prime alternative or both kernels being 1.

## Lean power trace input

`Yamamura.Research.PrimeSquareLargeCollisionScale` compiled and kernel-replayed clean (truncated lift-log additivity fragment). Additionally `Yamamura.Research.PowerTraceModInput` kernel-checks the power-trace inputs: power sums are Frobenius-invariant in `ZMod p` (`∑xᵢ^p = ∑xᵢ`, and iterated `∑xᵢ^(p^k) = ∑xᵢ`), plus depth-five factorizations. Registered as graph node `power-trace-mod-input`. The relative norm expansion mod `q^5` assembly and trace/`e₂` divisibility remain unformalized.
