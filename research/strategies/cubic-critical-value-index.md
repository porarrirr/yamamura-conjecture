# Cubic critical-value index and ramified baseline subtraction

Refs #1 (target/exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7542543878), #96/#231/#234/#235/#238/#239/#247/#251/#253/#254/#255/#256; concurrent #260/#262/#264/#266/#267/#268. Primary role: mathematical research.

The ordinary critical-value cross index and its prime-to-n cut criterion independently appeared in #262 while this work was in progress; credit #262 for those results. #268 obtains exact shared support via coefficient content of a scalar-twist polynomial. The distinct delta here is the **integral cubic divided difference special to the truncated logarithm**, an explicit forced ramified divisor of its cross index, and a residual-index obstruction to cancellation across different tame reductions (including rationality of the only possible common reduction when the residual index is a p-unit). This is not a universal nonsquareness proof or a priority claim for ordinary index arguments.

## 1. Cubic integral identity

Let n>1 be odd, L=lcm(1,...,n), A=L F_n, Q=(X^n-1)/(X-1). For disjoint nonempty blocks S,T of nonidentity divisors of n, let Z_S,Z_T be the corresponding sets of roots of unity; A_S=prod_{z in Z_S} A(z), and similarly A_T. These are products of the actual positive odd norms R_d. For an odd square n the rational discriminant has squareclass of the full product.

For distinct nonidentity nth roots z,w put delta=w-z and Q_{zw}=Q/((X-z)(X-w)). Write Q_{zw}(z+Y)=sum_{j=0}^{n-3} c_j Y^j with algebraic integer coefficients (monic exact polynomial division). Since A'=L Q, formal integration gives

    C(z,w) = (A(w)-A(z))/(w-z)^3
           = -sum_{j=0}^{n-3} (L/((j+2)(j+3))) c_j delta^j.

Consecutive j+2,j+3 are coprime and both <=n, so their product divides L. Thus C(z,w) is an algebraic integer. This is stronger than ordinary divided-difference integrality and uses the actual harmonic coefficients. It is independent of any constant shift of A. The mod-2 reduction of A is a nonzero monomial X^(2^floor(log2 n)); distinct nth roots stay distinct modulo any prime above 2, and this monomial permutes them. Hence no difference of actual critical values is zero, and each C(z,w) is a 2-unit.

Set J_3(S,T)=abs(prod_{z in Z_S,w in Z_T} C(z,w)). The product is Galois invariant, hence a positive odd integer. If H_S(U)=prod_{z in Z_S}(U-A(z)) and P_S(X)=prod_{d in S} Phi_d(X), with H_T,P_T analogous, then exactly

    abs Res(H_S,H_T) = abs Res(P_S,P_T)^3 J_3(S,T).

The global characteristic polynomial H of all nonidentity critical values satisfies

    disc(H) = disc(Q)^3 * K^2,

where K is the absolute product of C(z,w) over all unordered distinct pairs, a positive odd integer (C is symmetric, so the product is Galois invariant). For odd square n, disc(Q)=n^(n-2). These identities do not assert that the constant term of H is a square.

## 2. Forced ramified divisor

Fix an odd prime p|n, E=v_p(L)=floor(log_p n), and extend v_p with v_p(p)=1 to a splitting field. For any two roots with the same reduction, their ratio has order p^r (r>=1), and v_p(w-z)=1/phi(p^r). Taylor coefficients of A(z+Y) in degree j>=1 have valuation >=E-v_p(j), by A'=L Q and coefficientwise division by j. Consequently

    v_p(A(w)-A(z)) >= T_r := E-r+1+1/(p-1).

Indeed putting k=v_p(j), j>=p^k, gives E-k+p^k/phi(p^r). The forward difference of this latter function in k is -1+p^(k+1-r), so its minimum is attained at k=r-1,r. The same estimate applies if one root is the identity; no stationarity assumption is needed in this Taylor bound.

For a cross pair with common reduction, therefore

    v_p(C(z,w)) >= B_r := T_r - 3/phi(p^r).

For odd square n and p|n this is positive: E>=v_p(n)>=2; for r=1 it is E-2/(p-1)>0, and for r>=2 it is at least 1. For a pair with distinct reductions, v_p(C)>=0 by integrality, and if both shifted values A(z)+c,A(w)+c (c any integer) have positive valuation, then v_p(C)>=1. To see the latter, compare each root with its prime-to-p part z_0. The difference of A-values is >1 in valuation by the estimate above (or zero if z=z_0). The shifted value at z_0 lies in an unramified field, hence a positive valuation there is an integer >=1. Thus every singular root, wild or tame, has v_p(A(z)+c)>=1.

The forced baseline is computable solely from the conductors. Write d=p^i a, b=p^j a' with p coprime to aa'. A cross pair with the same reduction is possible exactly when a=a'. Since the blocks are disjoint d!=b, this then forces i!=j and r=max(i,j). There are exactly phi(a) phi(p^i) phi(p^j) pairs sharing a reduction, each with that r. Put

    beta_p(S,T) = sum_{d=p^i a in S, b=p^j a in T}
                    phi(a) phi(p^i) phi(p^j) B_max(i,j).

This is a nonnegative integer: the count is divisible by phi(p^r), and hence by p-1. In particular

    J_red(S,T) = J_3(S,T) / prod_{p|n} p^beta_p(S,T)

is a positive odd integer. This removes the known compulsory ramified contribution rather than retaining the entire degree-prime correction of an ordinary index.

## 3. Residual index obstruction, all shifts

For p|n let Z_S^+(c) be the roots in Z_S where v_p(A(z)+c)>0; define Z_T^+(c) similarly. Then

    v_p(J_red) >= #{(z,w) in Z_S^+(c) x Z_T^+(c):
                    reductions of z,w are distinct}.

More precisely one can replace each distinct-reduction contribution by min(v_p(A(z)+c),v_p(A(w)+c)), and each common-reduction contribution, after subtracting its baseline, by max(0,min(v_p(A(z)+c),v_p(A(w)+c))-T_r). The sum is bounded by v_p(J_red): apply the ultrametric inequality to the difference and the baseline separately and sum. There is no dependence on c in the index or its forced divisor. For p not dividing n there is no baseline and every cross pair has distinct reductions, so the ordinary all-depth cross bound of #262 holds unchanged.

In particular, if p|n, p does not divide J_red, and p divides both shifted block norms, then all singular roots in both blocks have **one and the same reduction** in the algebraic closure of F_p. Both sets are nonempty; otherwise the norm valuation would be zero. Any pair with different reductions would force a positive residual valuation. Frobenius preserves both sets, so the common reduction belongs to F_p^*. Thus every supported conductor in S or T has the same tame part a, with a|(p-1); all singular tame roots lie at that single residue. This conclusion is not obtained by merely knowing p divides the ordinary cross index, because coincident tame roots already force a large index valuation even when no values are singular.

For a quantitative version, if d=p^i a in S and b=p^j a' in T are both supported at p, write f=ord_a(p), g=ord_a'(p), with ord_1=1. Every singular tame residue has all phi(p^i) wild lifts in d, and Frobenius supplies at least f singular tame residues. If a!=a', the residual index valuation is at least f g phi(p^i) phi(p^j). If a=a', it is at least f(f-1) phi(p^i) phi(p^j) (choose one orbit on each side; if the orbits differ the bound is even larger).

For the actual shift c=0 and a complementary partition, if P_n is square then the two block squarefree kernels coincide. Each odd prime in that kernel either divides J_red or is a degree prime whose supported conductors across both blocks have a single rational tame reduction as above. This is a structural restriction on cancellation, not an assertion that the latter case is impossible. At split primes outside n it gives the existing ordinary index obstruction, not a new improvement on #262/#268 there. The residual bound can be combined with conductor-character cuts of #260/#267; no universal cut violation is yet proved.

## 4. Exact arithmetic controls

The standalone checker evaluates the actual critical-value characteristic polynomials using the constant-free harmonic polynomial (translation leaves the cross-resultant unchanged); the norms are recovered by evaluating at -L. Eight exact cross-resultants verify cubic divisibility, oddness, the predicted ramified divisor, and gcd divisibility. For example:

| n | d,b | p | beta_p | v_p(J_3) |
|---:|---|---:|---:|---:|
| 9 | 3,9 | 3 | 12 | 12 |
| 25 | 5,25 | 5 | 88 | 88 |
| 49 | 7,49 | 7 | 276 | 276 |
| 441 | 3,9 | 3 | 48 | 48 |
| 441 | 3,21 | 7 | 32 | 56 |
| 225 | 5,15 | 3 | 24 | 40 |
| 225 | 3,75 | 5 | 84 | 124 |

At n=49 the actual lower norm is nonsquare and coprime to n J_3, giving the already known degree certificate (credit #262); no new finite coverage is claimed. At n=225,p=3,d=3,9 both actual norms have positive valuations 2 and 6, beta_p=36 and v_p(J_3)=36: a zero residual index does not rule out shared ramified support at the same rational tame residue. This example is outside the hard quarter and is not an odd/odd cancellation counterexample. The main eight-control checker also checks 76,904 Taylor lower-bound inequalities with p=3,5,7,11 and E=1..4, r=1..E, 1<=j<=p^E.

## 5. Limit and handoff

A global nonzero valuation row is still not guaranteed: the unramified split collisions of #62/#73, the abstract obstruction #255, and the genuine local squares #256 are compatible with the bounds. The height of J_3 can be much larger than a marked norm even after ramified subtraction. No uniform upper bound that forces failure of the cut condition was found. First outstanding mathematical obligation: show every hard square has a complementary cut whose odd kernel violates the residual-index/rational-tame condition, or combine with an independent witness theorem. Do not infer nonsquareness merely from a nontrivial cubic index.

Lean 4.36.0 now contains `Yamamura.Research.CubicCriticalValueIndex`: kernel-reduced exact ramified valuation rows, residual-zero control at `n=225,p=3`, norm-valuation positivity, controlled degree factorizations, and replay dimensions. The integral cubic divided-difference identity, Taylor coefficient bound, valuation/counting lemma, norm/root reduction counting, and residual-index obstruction remain unformalized. Local verification: exact Python/SymPy checker completed successfully (eight cross-resultants, predicted baselines including the `n=225` zero residual case, and 76,904 Taylor controls); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). Candidate prose, no changes to Target, Result, graph, selected route or verification files. First formal obligation: integral cubic identity via formal antiderivative and coprime consecutive denominators, then Taylor coefficient bound and norm/root reduction counting. Next:

    python3 Yamamura/Research/check_cubic_critical_value_index.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py
