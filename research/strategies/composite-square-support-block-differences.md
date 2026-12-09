# Aggregate exact-support blocks of actual cyclotomic norms

Refs #1 (target, exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7544892046), #231/#234/#235/#238/#239/#247/#253–#256/#283/#284/#289–#293/#300/#302/#306/#308/#309. Primary role: mathematical research. Credit #306 for the individual conductor cyclic finite-difference theorem, #300 for the p=11 mixed-block cancellation, #202/#151 for the actual resultant bridge, #163/#294 for fixed/bounded detector escape. New scope: sum over all exponents of a fixed prime support before taking differences; allow terminal residues in a 2-group even if the prime residues are outside it, and treat noncyclic 2-torsion for composite orders. No global solution or new finite degree coverage claimed.

## 1. Actual support-block formula

Let n=s²=prod_i q_i^(2a_i), s odd, q_i distinct primes, a_i>0. Write L=lcm(1,...,n), A=L F_n, R_d=Res(Phi_d,A) for d>1 dividing n, and P=prod R_d. Positivity and the squareclass bridge are as in #151/#202/#306; replacing A by F_n changes each factor by the square L^phi(d).

Let p>=5 be prime, p=3 mod 4, p not dividing n, and 2p^e<=n<3p^e for e>=1. Put z=-2 in F_p. Assume z has odd order r>1 (r may be composite) and gcd(r,n)=1. Because r does not divide any divisor of n, all Phi_d(z) are nonzero. The reduction A mod p is (L/p^e)(X+X²/2)^(p^e). By resultant multiplicativity, the oddness of p^e, Res(Phi_d,X)=1 and even phi(d),
lambda_p(R_d)=lambda_p(Phi_d(z)).
Here lambda_p is the quadratic character written additively in F_2 on F_p^*. In particular all R_d are p-units. No transfer of auxiliary prime valuations is used.

For u in U=(Z/rZ)^*, define f(u)=lambda_p((z^u-1)/(z-1)); f(1)=0. For m|n,
f(m mod r)=sum_{d|m,d>1} lambda_p(R_d).
All the R_d in this identity are evaluated at the SAME ambient n, not at degree m. Indeed the product of Phi_d(z) is (z^m-1)/(z-1). Put x_i=q_i^(2a_i) mod r. For nonempty S of prime indices define B_S=prod_{d|n, supp(d)=S} R_d and C_S=lambda_p(B_S). Boolean Möbius inversion gives the exact formula
    C_S = sum_{T subset S} f(prod_{i in T} x_i).
Proof: for each T, f(prod x_i)=sum_{empty≠S subset T} C_S. Summing over T subset S counts each smaller support an even number of times and S once. Equivalently, for commuting shifts T_x f(u)=f(ux),
    C_S = (prod_{i in S}(1+T_{x_i}) f)(1).
This also follows by telescoping the 2a_i individual prime-exponent differences of #306. In particular the exponent sum changes the effective shift from q_i to q_i^(2a_i); the underlying prime need not lie in the chosen 2-subgroup.

All nonempty support blocks are disjoint and exhaustive. Consequently sum_S C_S=f(n mod r). For the valuation matrix V_{ell,d}=v_ell(R_d) mod 2, c=(lambda_p(R_d)) is a linear combination of rows V_{ell,*} with ell !=p, weighted by lambda_p(ell). Thus if sum_S C_S=1, some ell with lambda_p(ell)=1 has odd v_ell(P); this excludes arbitrary high-prime cancellation. If sum_S C_S=0, this row does not witness nonsquareness even if individual C_S or c_d are nonzero.

## 2. Exact annihilation and boundary for terminal residues

Because z has odd order and -1 is a nonsquare mod p,
    f(-u)=f(u)+1
for every u in U: the ratio of the two arguments is -z^(-u).

(a) If x_i=1 and i belongs to S, then C_S=0. If x_i=-1, C_{ {i} }=1 and C_S=0 for every S containing i of size >=2. Indeed (1+T_{-1})f is the constant 1, annihilated by any further difference. This requires no cyclicity and no condition on the remaining terminal residues.

(b) Suppose a cyclic 2-subgroup H=<g> of U has order B=2^h, h>=1, with g^(B/2)=-1. For a given S assume all x_i in H, not necessarily q_i in H. Write x_i=g^(k_i), 0<=k_i<B. If no k_i=0, put W=sum_{i in S} 2^v_2(k_i) and M=B/2. Then W=M implies C_S=1, and W>M implies C_S=0. Proof: restrict f to H and put D=1+T_g. D^M f=1, D^(M+1) f=0. Each 1+T_g^k equals D^(2^v2(k)) times a polynomial in T_g taking value 1 at 1, since the odd part of k is odd. Multiply and apply to f. If q_i=g^j, the weight now uses 2a_i j modulo B, not j; if a terminal power is identity the whole block vanishes. This is strictly an aggregate rule: individual norm factors in a neutral block can have negative character.

(c) Composite-order noncyclic case: assume x_i²=1 for all i in S, and let H_S be their F_2-span in U[2]. If the x_i are linearly dependent then C_S=0 because each element of H_S occurs an even number of times among the subset products. If they are independent, C_S=sum_{u in H_S} f(u). If -1 belongs to H_S, partition H_S into antipodal pairs; each contributes 1. Consequently C_S=1 for rank 1 and C_S=0 for rank >=2. No claim for spans not containing -1; they can have either sign. This does not require a cyclic group or prime r.

For instance, for p=131, ord_p(-2)=65 and U(65)[2]={1,14,51,64}. At hard degree n=820650609=28647²=3^6*1061², e=4 and the two terminal residues are 14,51 with product -1. The mixed block is square in Q_131, and the two singleton blocks have opposite signs, hence the full actual P is nonsquare. In contrast n=6620329=2573²=31²*83², e=3, has residues 51,64; the two singleton blocks are both negative and the mixed block is positive. The full product is square in Q_131. These are exact consequences of the actual norm congruence, not full integer resultant evaluations.

## 3. Simultaneous factorwise cancellation obstruction

Fix a nonempty finite pool of primes p>=5 with p=3 mod 4 and odd orders r_p=ord_p(-2)>1. Fix any t>=2 and any positive exponents a_1,...,a_t. Let R=lcm_p r_p, and choose distinct odd primes q_i=-1 mod R outside the pool. Then for every p in the pool at which n=prod q_i^(2a_i) lies in Band 2, all x_i=1. Every support block is a square in Q_p. Nevertheless each pure prime-power conductor q_i^j, 1<=j<=2a_i, has NEGATIVE character: its two successive endpoint residues alternate 1,-1, so the difference is f(-1)+f(1)=1. Each mixed conductor has zero character because two antipodal differences annihilate f. Thus there are exactly 2 sum_i a_i negative actual factor characters and their total is even at every active pool prime. This rules out the proposed implication that nontrivial individual factor characters, even in every pure block, force a nonzero total character.

Such degrees can be made arbitrarily large and hard-quarter, with any ONE designated pool prime p active: fix t-1 of the primes, C=prod_{i<t} q_i^(2a_i), and vary q_t in the fixed reduced progression -1 mod R. By irrationality of log_2 p, infinitely many e have (25/16)2^k < 2p^e < (13/8)2^k. The interval [2p^e,(17/8)p^e] is contained in both bands (as in #306). The corresponding interval for q_t=(n/C)^(1/(2a_t)) has fixed ratio (17/16)^(1/(2a_t))>1 and goes to infinity. PNT in fixed AP gives a prime in it for all sufficiently large such e. Distinctness and avoidance of the fixed pool hold after discarding finitely many. No simultaneous activity of all pool primes is asserted, nor any local square conclusion outside Band 2. The precise difference from #163/#294 is simultaneous factorwise nontriviality and block neutrality with any prescribed number of distinct prime factors and exponents, not a stronger least-witness bound.

Concrete example: n=51854401=7201²=19²*379² is hard-quarter and in Band 2 at p=11,e=7. All four pure factors have negative character, all four mixed factors positive, and the product square in Q_11. This is NOT a counterexample to Yamamura's conjecture.

## 4. What remains

The above provides exact mixed-support aggregation and obstructions to inferring a total witness from the rank or number of nonzero conductor rows. At a fixed nonsingular Band-2 detector, aggregation does not change f(n); reweighting columns cannot establish the required all-one relation. Any proof of the target still requires a degree-adaptive detector with f(n)=1, an independent odd valuation, or a different global argument. Neither #253/#254 support budgets nor #283/#284/#290 low-block independence excludes full cancellation at split high primes (#255). The ramified inflation results #291–#293 and #309 are not an inverse implication for arbitrary prime factors.

Verification: exact hosted V8 checker passed 3372 exponent-block comparisons (recursive divisor inversion versus Boolean formula), 160 involution triples, and 4 exact hard-quarter/band certificates, including composite order 65. Synthetic residue tuples are algebraic controls, not necessarily prime factorizations. No full giant integer resultants evaluated. Node CLI, fresh checkout, Lean/Lake/Elan, cache, project tests and verifier NOT RUN; git ls-remote failed DNS. The companion Lean candidate only states elementary telescoping and antipodal annihilation, not the actual norm bridge or final theorem. Draft only; no changes to Target, Result, graph, route, verifier, or STATUS.

Replay:
    node Yamamura/Research/check_composite_square_support_blocks.js
    lake exe cache get
    lake env lean Yamamura/Research/CompositeSquareSupportBlocks.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

First formal obligation: check the elementary Lean candidate, then formalize the finite Boolean inversion and band-to-resultant bridge. First remaining mathematical obligation: prove a pointwise detector-selection theorem (including non-Band-2 alternatives) for every prescribed remaining composite square, not merely unbounded subfamilies. No formal status promotion.

## Lean verification and Moebius input

`Yamamura.Research.CompositeSquareSupportBlocks` compiled and kernel-replayed clean (telescoping and antipodal differences). Additionally `Yamamura.Research.BooleanMoebiusInput` kernel-checks the Boolean Möbius inversion kernel: the alternating binomial collapse `∑ C(n,k)(-1)^k = 0` for `n ≥ 1` (and `= 1` at `n = 0`), plus the parity sign flip under insertion. Registered as graph node `boolean-moebius-input`. Full Boolean Möbius inversion over exact-support blocks and the actual norm bridge remain unformalized.
