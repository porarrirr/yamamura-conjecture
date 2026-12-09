# Weighted multiplicative residue paths for actual complementary Smith collision budgets

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7550599968)), #253/#254/#373/#395/#396/#397/#402/#412/#413/#414/#415/#421/#423/#428/#429/#431. Primary role: mathematical research; target/exploration. Base 00c744462ecc6345bdaab4d24841d3acf07b9029. Concurrent #429 gives defect packing with tensor cost; #431 gives full-order packing with prime count; #428 gives nonbinary edge signatures. Credit all. The narrower distinct delta is a joint **residue-class weighted multiplicative shortest-path budget** using BOTH conductor residue degrees, the least possible odd integer in the class, and optionally simultaneous actual norm sizes. For quadratic probes it does not require extracting a canonical squarefree kernel. No priority on the underlying support or packing lemmas, no claim of dominance over fully factored tests.

## 1. Actual quantities

Fix odd n=s²>1, L=lcm(1,...,n), A=L F_n, D={d>1:d|n}, R_d=Res(Phi_d,A), C_d=Z[zeta_d]/(A(zeta_d)). Each R_d is positive and nonzero: conjugate pairing gives positivity once nonzero, and A modulo 2 is a monomial since the unique index of maximal 2-valuation is the largest power of 2 <=n. Thus each R_d is odd. The derivative G_n=(X^n-1)/(X-1) is monic and the leading coefficient of F_n is 1/n. The discriminant is n L^(1-n) prod R_d, with square prefactor since n is an odd square.

Partition D into nonempty complementary blocks U,V. Fix any prime sector S contained in {p>n}; write strip_S(x)=prod_(p in S) p^v_p(x), K=sf(strip_S(prod_(d in U) R_d)), X=strip_S(prod_(d in U) R_d), Y=strip_S(prod_(e in V) R_e), and T=strip_S(prod_(d in U,e in V) |C_d tensor_Z C_e|). All are finite actual positive integers. Let M be any odd multiple of n whose prime factors are <=n, G any finite abelian group, and chi:(Z/MZ)^* -> G a homomorphism. For a unit residue a mod M let h(a) be the least odd positive integer >n in that class. It is a lower bound for every actual prime in S of that class; no Dirichlet theorem is needed.

For d in D set f_d(a)=ord_d(a), B_d(a)=ord_rad(d)(a), J_d(a)=f_d(a)/B_d(a). Call d eligible at a if f_d is odd and (J_d+1)f_d<=n. Optional sound filters, e.g. #430's improved capacity, can further restrict eligibility but are not used here. A label a is eligible for the cut if it has an eligible d in U and an eligible e in V. Define w(a)=min f_d(a) f_e(a) over such pairs. If no pair exists discard a.

## 2. Proof of the support and cost bounds

For any actual p>n with v_p(R_d) odd, the cyclotomic extension is unramified at p and each prime ideal has residue degree f=ord_d(p). Hence f divides v_p(R_d) and is odd. A primitive d-root z in the residue field is a zero of F_n. The #253 support bound (J+1)f<=n follows as below; this also records the precise hypothesis p>n.

Put B=ord_rad(d)(p), J=d/gcd(d,p^B-1), so by odd-prime LTE f=BJ and y=z^J has degree B and order d/J>1. All J roots of X^J-y are conjugates over F_(p^B), hence are zeros. Write M0=n/J, F_n(X)=sum_(r=1)^J X^r B_r(X^J), B_r(Y)=sum_(i=0)^(M0-1) Y^i/(Ji+r), adding Y^-1 to B_J. All B_r(y)=0. With E=JY d/dY and S0=1+Y+...+Y^(M0-1), (E+r)B_r=S0 and S0(y)=0. Set C=sum_(r=1)^J (-1)^(r-1) binom(J-1,r-1) B_r. Repeatedly applying E gives E^k B_r=(-r)^k B_r+sum_(i=0)^(k-1)(-r)^i E^(k-1-i) S0. Finite differences annul powers of degree <J-1, so E^k C(y)=0 for 0<=k<=J (the last term at k=J is proportional to S0(y)). Thus YC, a polynomial of degree <=M0 with nonzero constant coefficient, has multiplicity >=J+1 at every one of the B conjugates of y; derivative factorials are units as p>n. Hence B(J+1)<=M0, as claimed.

At p dividing R_d, C_d/p C_d is the quotient of F_p[X] by (Phi_d,A), with dimension at least f_d(p) because a common irreducible factor has that degree. Therefore when p divides both R_d and R_e,
v_p(|C_d tensor C_e|) >= dim_Fp((C_d tensor C_e)/p) >= f_d(p) f_e(p).
The second inequality follows from base change for tensor products. No equality or valuation depth assumption is needed.

Suppose now every p in S has even total valuation. Then K is also the V-side restricted canonical kernel. For every p|K some d in U and some e in V have odd valuations; their residue label a=p mod M is eligible and v_p(T)>=w(a), v_p(X)>=f_d(a), v_p(Y)>=f_e(a). These are facts about actual cyclotomic quotient groups, not arbitrary synthetic norm assignments.

## 3. Weighted path theorem

For t=0 or 1 define
    D_t(g) = min prod_i h(a_i)^(w(a_i)-t),
over finite words of eligible labels satisfying prod_i chi(a_i)=g; empty word allowed, min over no words = infinity. We also use D_count(g)=minimum word length and D_exp(g)=minimum sum_i(w(a_i)-1). These are finite-group shortest-path problems, not a factorization of T. The exact multiplicative distances can be computed with integer products and Dijkstra, allowing cost 1 (remove cycles; the identity path has cost 1). Repeated labels are allowed, a sound relaxation of distinct primes. If desired, impose an upper bound on length from a known upper bound for omega(K).

**Theorem.** If every p in S has even total valuation, then
    omega(K)>=D_count(chi(K)),
    T>=D_0(chi(K)),
    K|T and T/K>=D_1(chi(K))>=(n+1)^D_exp(chi(K)).
Any failure forces an actual p in S with odd discriminant valuation. Indeed, take the word consisting of the actual distinct prime divisors of K. It represents chi(K); their prime powers p^w(a) divide T, their powers p^(w(a)-1) divide T/K, and p>=h(a)>=n+1. Minimize over all words. If no word exists the even-total hypothesis is impossible. This proves the assertion without a prime distribution assumption.

**Joint budget version.** For nonnegative integers alpha,beta,gamma,delta, weight each label by
    h(a)^min_(eligible d in U,e in V)(alpha+beta f_d(a)+gamma f_e(a)+delta f_d(a) f_e(a)).
The multiplicative distance with these weights is at most K^alpha X^beta Y^gamma T^delta at chi(K). For each actual prime use its actual odd pair; the respective valuations on K,X,Y,T dominate the four exponents. Summation over primes and taking the minimum prove the claim. Unlike separate inequalities this can retain tradeoffs between the lower and upper residue degree of a pair. No universal height bound on X,Y,T is asserted.

If S is all p>n, and G has exponent 2, chi(K)=chi(X) can be computed without factoring any large norm: strip p<=n using local valuations, then evaluate the unit signature modulo M. The same squareclass representative may be taken from #397 or #402. In particular #396's local formula in principle supplies the small-prime stripping, but the proof above does not depend on its unformalized wild bridge. For general G one must use the canonical kernel or separately account for its square part, as in #428. Distances do not manufacture a prime: their violation forces an actual one; feasibility is merely a necessary condition, not evidence of a prime dividing a norm.

## 4. Strict arithmetic comparison and actual controls

At hard n=57²=3249, upper block {3249}, lower all other conductors, M=n, chi=identity, consider residue a=4. Its representative 3253 is prime; ord_57(a)=9, ord_3249(a)=171=9*19. H=9, Delta=3249/gcd(3249,a^9-1)=19. The coarse #429 defect demand alone costs 18 excess tensor units and permits one bin. The full order needs at least two distinct prime labels (#431's type of improvement), but there is also a strictly larger mandatory tensor exponent: at least 26 excess units. Indeed for a product with order divisible by 171 there must be an eligible label whose order is divisible by 9 and one whose order is divisible by 19. No label can meet both, since 19 does not divide H, J>=19, f>=171 and (J+1)f>=3420>3249. Each has lower-side f>=1, so the two excess costs are at least 8 and 18. Equality for the unweighted exponent is achievable by labels a^19 and a^153, of orders 9 and 19 respectively, whose product is a; both are eligible, with lower conductor 3 of residue degree 1. Thus D_count=2, D_exp=26, and the min sum of full tensor exponents is 28. The exact residue-sensitive integer D_1 is a 339-bit integer. Compared with defect-only bound T/K >=3250^18 this entails T/K>=3250^26 if the actual kernel had this residue. **This is an arithmetic demand control, NOT an assertion that the actual lower kernel at n=3249 equals 4 modulo n.** No new solved degree follows. #431 already supplies prime-count packing, not the two-sided residue-weighted tensor budget.

Independent integer resultant and multiplication-determinant checks at n=9,25,49,81 show that every pair of distinct conductor norms has gcd supported at primes <=n, so the actual large-prime tensor budget T=1 for every cut in these controls. For n=25 and n=49, take U={s}, V={s²}, q=11, M=lcm(n,11), chi=Legendre symbol mod11. The actual stripped lower norm has chi=-1. The allowed label subgroup DOES contain -1, so mere subgroup membership is silent; D_0(-1)=51 and 197 respectively, both >T. This forces an actual odd-valuation prime >n, on already solved degrees. Rank/private-prime methods already handle these controls (#415); no strict improvement over them on these actual degrees is claimed. No explicit new above-degree prime, no new degree frontier.

## 5. Verification and limits

Independent local Python/SymPy exact replay PASS: 153 eligible residues for the strict arithmetic example, shortest path count/excess/full costs, exact multiplicative distance; ten actual norm/resultant-vs-multiplication-determinant comparisons and two actual factorization-free sign certificates. No large canonical kernel for n=3249 computed. Lean 4.36.0 now compiles `Yamamura.Research.WeightedResidueCutBudget`: kernel-checked monotonicity/product/excess-factor lemmas plus exact strict residue-demand dimensions and replay dimensions. Actual tensor mod-`p` bounds, finite-group words, shortest-path/divisibility constraints, resultant bridges, and sign-certificate applications remain unformalized. Local verification: PASS exact Python/SymPy checker (153 eligible residues, strict count/excess/full costs, exact multiplicative distance, actual norm determinant comparisons, two factorization-free sign certificates); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (18254 build jobs plus kernel replay and audit). No Target/Result/graph/STATUS/route/workflow/verifier changes. Draft per AGENTS.md.

First remaining formal goal: formalize actual tensor mod-p bound, finite-group words and divisibility. Replay:
    python3 Yamamura/Research/check_weighted_residue_cut_budget.py
    lake exe cache get
    lake env lean Yamamura/Research/WeightedResidueCutBudget.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

First mathematical gap: force at least one violated budget for EVERY residual hard n, or an independent local witness. If K=1, all these distances are trivial; fully split primes can have w=1, and the collision tensor budget may be too large. Neither the condition nor its strict arithmetic comparison excludes these possibilities uniformly. The universal prime-existence obligation remains open. No complete proof, density inference or GRH claim.

## Lean verification status

`Yamamura.Research.WeightedResidueCutBudget` now compiles under Lean 4.36 and is kernel-checked: power monotonicity, componentwise product comparison, power splitting, and the lower excess bound `p·h^(w−1) ≤ p^w` — the weighted residue-path budget arithmetic. Registered as graph node `weighted-residue-cut-input`. Cyclotomic support, Smith tensor, and group-word bridges remain unformalized.
