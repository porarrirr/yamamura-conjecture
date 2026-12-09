# Height-free joint Band-2 selection and an actual full-seed conductor obstruction

Refs #1 (target/exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7550066035), #136/#141/#150/#156/#162/#201/#202/#248/#253/#274/#283/#348/#368/#372/#378/#384/#387/#388/#391/#392/#396/#397. Latest PR metadata checked through #401. Primary role: mathematical research. Credit #136 for the singular-prime splitting count, #348 for the effective joint-sign argument and exceptional averaging, #141/#201 for cyclotomic square-gap and conductor-divisor bounds. The distinct delta is removing the total auxiliary height assumption from #348; the full-seed obstruction below is a self-contained prime-power specialization of the earlier conductor-bound direction, not a new degree frontier.

## 1. Setup and all singular primes

Fix an odd square n=s^2>9. Put I=(n/3,n/2), A=L F_n, L=lcm(1,...,n), R_d=Res(Phi_d,A)>0 for d|n,d>1. All p in I are odd, p>sqrt(n), p does not divide n, and the leading band is m=2,e=1. Set C_d=Phi_(2d)(2) for d>1 and C=(2^n+1)/3=prod_(d|n,d>1) C_d. The actual normalized factor sign at a nonsingular p is (C_d/p) by pF_n= (X+X^2/2)^p modulo p and even phi(d); the normalization by L/p is also a square in each factor. The full product has the discriminant squareclass because n is square and n=1 mod 4. Credit #202/#283/#348 for this bridge.

Let S(n) be all p in I with p|C, regardless of the selected blocks. For each d, if p|C_d then p does not divide 2d, so ord_p(2)=2d and p=1 mod 2d. Distinct d have disjoint singular prime sets. For each d the number is at most min(log C_d/log(n/3), n/(12d)+1). Indeed distinct primes divide C_d and all are >n/3; the second bound counts integers in the required AP. Since C_d<=3^phi(d)<=3^d, split at d=sqrt(n log n) to obtain
    #S(n) << tau(n) sqrt(n/log n),
    sum_(p in S(n)) log p << tau(n) sqrt(n log n) = n^(1/2+o(1)).
This is the m=2 case of the approach of #136, with a convenient explicit split. Importantly, it counts every singular prime even if the selected auxiliary blocks have exponentially large height or overlap.

## 2. Height-free joint selector theorem

Take arbitrary nonempty selected conductor blocks B_i of the actual fixed polynomial, with auxiliary products E_i=prod_(d in B_i) C_d for i=1,...,k. Suppose their positive rational squareclasses are independent. Let Q be the lcm of the primitive quadratic character conductors of E_i. There exists an absolute effectively computable delta>0 such that for all sufficiently large n, effectively, if Q<=n^delta, every prescribed joint sign vector is realized at a common nonsingular p in I for ALL actual conductors. There is NO condition on the product height W of the auxiliary factors, unlike #348. In particular the statement remains valid when log W is comparable to n. This is a conditional-on-the-actual-conductor-size theorem, not a conjectural analytic assumption.

Proof: the character map on (Z/Q)^* is surjective by independence, so each sign fiber has phi(Q)/2^k classes and 2^k<=phi(Q)<=Q. Use the published unconditional Thorner–Zaman Theorem 1.1, Remarks 1.2–1.3 and effective bounds (1.2),(1.7) (https://arxiv.org/pdf/2108.10878, published Math. Z. doi:10.1007/s00209-023-03414-3), exactly as #348: x=n/2,h=n/6, lambda(a) >> Q^(-1/2) uniformly for reduced classes, and no-exception lambda=1. Choose epsilon=1/100 and delta<1/24 sufficiently small in terms of the effective error constants. Then lambda h/phi(Q) >> n^(1-3delta/2) dominates x^(32/37+epsilon), and the relative error is <1/2 for large n (log(x/h)=log 3, log Q<=delta log n, other denominator terms are o(log n)). Each class contributes >=lambda h/(2phi(Q)). Thus each fiber has log-prime mass >> n/(2^k sqrt Q) >= n^(1-3delta/2). Removing all p in S(n) costs only n^(1/2+o(1)); the inequality is strict for sufficiently large n, uniformly in all block choices and k. This is the added step absent from #348: its general log W bound is replaced by the actual fixed-degree torsion count. The surviving prime is admissible for every factor and realizes all requested actual block signs by the bridge. No density-in-n argument, no fixed witness prime, no GRH.

For one nontrivial auxiliary character the bound can be strengthened to >>n log-prime mass for the negative sign: if an exceptional character is the same character then lambda>=1 on its negative fiber; if different, exactly half of the negative fiber has exceptional sign -1, also lambda>=1; without an exception all classes have lambda=1. Orthogonality proves the fiber counts. This gives a formal implication for the full block: if Q=4 sf(C)<=n^delta then the actual full discriminant has a nonsingular p witness. The next section proves this implication is **vacuous for the full block** at the allowed delta; do not claim it solves any new degree.

## 3. Elementary pure-prime-power lower bound for the actual full auxiliary kernel

For every odd s>1 put n=s^2 and D=sf((2^n+1)/3). For every q^a||s and 1<=j<=2a, except (q,j)=(3,1), there exists a distinct prime r_(q,j) with ord_r(2)=2q^j and odd v_r(D). Consequently
    D >= prod_(q^a||s) prod_(1<=j<=2a, (q,j)!=(3,1)) (2q^j+1) > n.
The last strict inequality follows by retaining just j=2a for each q. This is a direct prime-power specialization of #201's broader divisor-weighted lower bound; it does not require #141's general mixed-prime gap.

Proof. U=Phi_(2q^j)(2)=(x^q+1)/(x+1), x=2^(q^(j-1)). For j=1, U=3 mod 8, hence nonsquare. For j>=2, write q=2m+1, x=2^k with k>=2m+1. Approximate sqrt(U) by
    S=sum_(i=0)^m (-1)^i binom(2i,i) x^(m-i)/4^i.
The alternating binomial series of (1+1/x)^(-1/2) has decreasing terms, hence the truncation error after multiplying by x^m is <1/x. Multiplying by sqrt(1+x^(-q)) changes x^m(1+1/x)^(-1/2) by at most (1/2)x^(-m-1). Thus |sqrt(U)-S|<1/x+1/(2x^(m+1))<1/4^m. For i<m all terms of S are integers because k(m-i)>=2i. The final term has numerator strictly between 0 and 4^m in absolute value, so S is nonintegral with distance >=1/4^m from every integer. U is nonsquare.

By the elementary cyclotomic LTE support identity, if an odd prime r divides Phi_(2q^j)(2), either ord_r(2)=2q^j or 2q^j=ord_r(2)*r^h for h>=1. The latter forces r=q and ord_q(2)=2, hence q=3, and has valuation one. Alternatively this follows directly from the ratio (2^(q^j)+1)/(2^(q^(j-1))+1): any nonprimitive divisor has order 2q^i, i<j, and by LTE its valuation in the ratio is v_r(q), so it must be q with order 2. For q>=5, all factors are primitive and U is nonsquare, hence an odd valuation occurs at a primitive r. For q=3,j>=2, v_3(U)=1 by LTE, U=1 mod8 by the ratio formula, so U/3=3 mod8 and some primitive r has odd valuation. This is why (3,1) is excluded.

For each chosen r, r>=2q^j+1, so r!=q,3. LTE now gives
    v_r(C)=v_r(2^(q^j)+1)+v_r(n/q^j)
           =v_r(U)+2v_r(s),
which is odd, because r does not divide the lower numerator and r!=q. Distinct pairs (q,j) have distinct orders, hence distinct r. More strongly the product of the odd primitive kernels of all these prime-power U's divides D. This proves the bound.

In particular D>n and Q=4D>4n, whereas the selector theorem needs delta<1/24. No actual full seed can satisfy it. #162's private-prime theorem points to the same obstruction; the pure-prime-power proof above makes it unconditional without depending on its mixed gap candidates. The height-free selector still applies to proper independent blocks, but does not control the complementary sign. Under full square, independent marked actual block squareclasses force at least k distinct odd valuation rows on those blocks (rank k), and every such row has even total parity across a partition containing the blocks; for disjoint blocks each has another odd block somewhere. #397's energies for the marked blocks retain these classes. This is a necessary collision constraint, not a contradiction; the high-complement block can cancel them. No universal p>n witness follows from the auxiliary primes, as #234 documents.

## 4. Verification and remaining obligation

Independent Python/SymPy 1.14.0 local replay: 99 odd square degrees (22 hard), 25243 Band-2 prime pairs, 16 singular pairs, 132 full/individual actual modular resultant controls from coefficient-by-coefficient pF_n; 38 exact square-gap controls, 80 independent LTE/order controls, five complete kernel lower-bound controls. No new degree coverage claimed. The tests do not prove the analytic theorem. Lean 4.36.0 now compiles `Yamamura.Research.HeightFreeBandTwo`: kernel-checked denominator/split-capacity/finite-existence arithmetic plus exact hard-degree scale and replay dimensions. Singular-prime splitting bounds, prime-power square gaps, LTE witnesses, Thorner-Zaman analytic estimates, actual cyclotomic sign bridge, and conductor-floor obstruction remain unformalized. Local verification: PASS both exact Python/SymPy checkers (99 square degrees/22 hard, 25,243 prime-band pairs, 16 singular pairs, 132 resultant controls; 38 square gaps, 80 LTE/order controls, 5 kernel-floor controls); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. No Target, Result, graph, STATUS, route, workflow or verifier edits. First formal goal: compile HeightFreeBandTwo.lean, then formalize the exact singular set count, elementary square gap and imported AP estimate. Reproduce:
    python3 Yamamura/Research/check_height_free_band_two.py
    python3 Yamamura/Research/check_prime_power_kernel_floor.py
    lake exe cache get
    lake env lean Yamamura/Research/HeightFreeBandTwo.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

First mathematical gap: for an arbitrary prescribed hard square, obtain a signed-character bound specific to the actual exponentially large conductor or an independent large-prime witness for the true harmonic norms. The proof of #396 determines exact local classes, not a moving-prime selector. #397 compresses actual Smith profiles but admits even energy at every prime. The new theorem closes neither gap and rules out simply combining the small-conductor AP estimate with the full auxiliary block. No universal proof, no newly excluded actual degree.

## Lean verification status

`Yamamura.Research.HeightFreeBandTwo` now compiles under Lean 4.36 and is kernel-checked: sign-denominator bound `2^k·Q ≤ B²`, split capacity `min a b ≤ H`, and cardinal escape `T.card < S.card ⇒ ∃ a∈S, a∉T` (the fiber-escape input to the joint sign selection). Registered as graph node `height-free-band-two-input`. Singular counts, square gaps, the AP estimate, and actual cyclotomic bridges remain unformalized.
