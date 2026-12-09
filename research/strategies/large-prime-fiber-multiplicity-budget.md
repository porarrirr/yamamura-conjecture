# Large-prime full-fiber multiplicity budget across actual cyclotomic factors

Refs #1 (target/exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7542128096), #69/#85/#96/#167/#231/#235/#239. Role: mathematical research. Candidate prose proof, no formal claim. The delta is a stronger large-prime bound and a simultaneous-conductor exclusion, not another degree frontier.

## 1. Exact full-fiber lemma

Let n>1 be odd, p>n prime, and let J>1 divide n. Write M=n/J, work in the algebraic closure of F_p, and set
    Q(Y)=1+Y+...+Y^(M-1),
    E=J Y d/dY,
    C(Y)=sum_(h=0)^(M-1) Y^h / prod_(r=1)^(J-1)(Jh+r),
    B_r(Y)=sum_(h=0)^(M-1) Y^h/(Jh+r) (1<=r<J),
    B_0(Y)=1+sum_(h=1)^M Y^h/(Jh).
All denominators are units because p>n. The exact decomposition is
    F_n(X)=B_0(X^J)+sum_(r=1)^(J-1) X^r B_r(X^J).

Define H to be the monic gcd of Q and all B_r for 1<=r<J. Since p>n, Q is squarefree and its roots are the nonidentity Mth roots of unity. Then
    H^J | C,   gcd(H,C^(J))=1,   J deg H <= M-1,
where C^(J) denotes the Jth ordinary derivative. Moreover the set of y!=1, y^M=1 such that F_n vanishes at every root of X^J-y is exactly the root set of gcd(H,B_0).

Proof. As in #85, put P_r(T)=prod_(1<=t<J,t!=r)(T+t). Coefficientwise P_r(E)C=B_r. The P_r form a basis of the degree <=J-2 polynomial space, by evaluation at the distinct elements -r. Thus simultaneous B_r(y)=0 is equivalent to E^i C(y)=0 for 0<=i<=J-2. The key additional identity, specific to a complete nth-root fiber and not used in the large-prime rank bound of #167, is
    prod_(r=1)^(J-1)(E+r) C = Q.
At a root y of H, the right side vanishes, and the monic product on the left gives E^(J-1) C(y)=0. Apply E once more: E^J C(y)=E Q(y) != 0, because Q has simple roots and Jy!=0. The Euler powers are triangular combinations of ordinary derivatives, with diagonal (Jy)^i. Since J<p, all factorials up to J are invertible; hence the multiplicity of y in C is EXACTLY J. Conversely if Q(y)=0 and C has multiplicity at least J, every B_r(y)=0. This proves the divisibility, exact multiplicity, and bound because deg C=M-1. It also gives the exact identity
    H = gcd(Q, C, C', ..., C^(J-1))
with monic gcds. For the full fiber, X^J-y has J distinct roots. The expression B_0(y)+sum X^r B_r(y) has degree <J, so it vanishes on the whole fiber iff every coefficient vanishes. This proves the final claim, including the otherwise independent constant row.

This strengthens #85's general harmonic fiber technique by one multiplicity using the complete geometric derivative; #167's large-prime argument used only ordinary Cauchy rank and rational interpolation. No new assumption on square classes is introduced.

## 2. Consequences for simultaneous actual norm divisibility

Write L_n=lcm(1,...,n), A=L_n F_n and R_d=Res(Phi_d,A) for d>1|n. For p>n define
    f_d=ord_rad(d)(p), g_d=gcd(d,p^f_d-1), D_d=d/g_d.
By simultaneous odd-prime LTE (as in #167/#231), ord_d(p)=f_d D_d and ord_g_d(p)=f_d. More generally, for every J|D_d, rad(d/J)=rad(d), and ord_(d/J)(p)=f_d D_d/J. Indeed removing a divisor of D_d only removes powers above the positive valuations of p^f_d-1; apply LTE again.

If p|R_d then a primitive dth root x satisfies F_n(x)=0, because p>n makes L_n a unit. For J|D_d, y=x^J has degree f_d D_d/J over F_p, and x has relative degree J over F_p(y). Its minimal polynomial is exactly X^J-y (monic of degree J and annihilates x), so all J roots lie in the F_n zero set. Also y!=1 because d/J retains rad(d). Thus each of the f_d D_d/J Frobenius conjugates of y is a root of H, and indeed of gcd(H,B_0).

For any set S of DISTINCT conductors d with p|R_d and a common J>1 dividing all D_d, their projected orders d/J are distinct, so the Frobenius orbits of projected roots are disjoint. The new aggregate bound is
    sum_(d in S) f_d D_d/J <= deg H <= floor((n/J-1)/J).
Equivalently, sum_(d in S) ord_d(p) <= n/J-1. In particular for one conductor with D_d>1,
    f_d D_d^2 <= n-D_d < n.
For primitive d=n this requires g_d > sqrt(n f_d), strengthening the old g_d>sqrt(n) of #231; compare the old additive bound n/D_d>=max(D_d+1,D_d+f_d-1) of #167. The inequality also gives a genuine cross-conductor capacity constraint, not merely a bound on each individual prime divisor. It applies to any valuations, hence also to odd-valuation cancellation edges of #96. If the common defect J=1 it gives no such new exclusion.

## 3. Exact hard-quarter controls, not new degree coverage

* n=3249=57^2, p=3253: p>n, f_n=9, D_n=19, g_n=171 and M=171. Old #167 bounds 171>=max(20,27) pass, odd residue degree 171 permits odd norm valuation under the old parity test. New bound requires 19*9<=170, false. Hence p does not divide R_n. Independent modular gcd of Q and the rows has degree zero.
* n=55225=235^2, p=55351: for d=2209=47^2 and d=n, f_d=23 and D_d=47; projected orders are 47 and 1175. The budget floor((1175-1)/47)=24 allows each 23-element orbit separately. Simultaneous divisibility would require 46<=24, impossible. Thus p cannot be a collision prime between these two actual norms. This is an exact arithmetic exclusion, not an assertion that p divides either norm.

Both n satisfy 6*2^floor(log2 n)<=4n<7*2^floor(log2 n).

## 4. Remaining obstruction and verification

For an odd square n the actual discriminant squareclass equals that of prod_(d>1|n) R_d by #151/#227/#231. The theorem above excludes more nonsplit collision candidates. It does NOT guarantee an odd valuation, a nonsquare unit, or a private prime for every hard square. In particular D_d=1 at every split prime, including the known #62/#73 collision controls; the argument cannot eliminate them. It also cannot turn the exceptional-count bound #228 into emptiness. Even a negative unit-character witness at one actual norm would need control of the other norms. The next mathematical obligation is to control split-prime cancellation or construct a witness independently of it; a complete proof remains open.

Exact local checker: python3 Yamamura/Research/check_large_prime_fiber_budget.py. 420 row-vs-ordinary-derivative gcd controls for odd n<=99, all J>1|n, the first four primes >n, plus the independent n=3249 gcd and the n=55225 arithmetic joint exclusion. No nonempty fibers in the small controls; no extrapolation. Python/SymPy versions are reported in the PR. Lean 4.36.0 now contains `Yamamura.Research.LargePrimeFiberBudget`: kernel-reduced exact hard-quarter scales, strict individual and aggregate exclusions, order rows, and replay dimensions. The coefficientwise Euler product identity, exact multiplicity at geometric roots, relative field-degree argument, disjoint projected orbit count, and norm-support applications remain unformalized. Local verification: PASS exact Python/SymPy checker (420 row/derivative gcd controls, independent `n=3249` gcd, joint `n=55225` arithmetic exclusion); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). First remaining formal goal: coefficientwise Euler product identity and exact multiplicity at a geometric root; then #167's relative field-degree argument and disjoint projected orbit count. Next commands:
    lake exe cache get
    python3 Yamamura/Research/check_large_prime_fiber_budget.py
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

No Target, Result, proof graph, active-route, or verification infrastructure edits. No formal or linked status promotion.
