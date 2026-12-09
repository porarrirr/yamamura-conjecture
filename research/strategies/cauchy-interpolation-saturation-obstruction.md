# A uniform Cauchy-interpolation obstruction to saturated harmonic critical fibres

Refs #1 (target/exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7550950215), #202/#248/#253/#254/#266/#279/#283/#354/#368/#372/#378/#384/#387/#388/#391/#392/#395/#396/#397/#426/#430. Primary role: mathematical research. Reviewed AGENTS, root graph/status, requested PR descriptions, full #253/#396/#397 strategies and recent PRs through #433 (not a full audit of every patch). Credit #253/#254 for the original capacity, #266/#279/#430 for stronger asymptotic Stepanov bounds, and concurrent #426 for the distinct residual-root filter. The theorem below eliminates equality uniformly rather than imposing a degree-dependent exceptional-prime resultant. No asymptotic dominance or new degree frontier is claimed.

## Theorem (paper proof with a fixed exact integer certificate)

For every odd integer m >= 7, every prime p > m, and every c in an algebraic closure of F_p, set

    f(X) = c + sum_(j=1)^m X^j/j,
    G(X) = 1+X+...+X^(m-1), r=(m-1)/2.

Then

    deg gcd(f,G) <= r-1 = (m-3)/2.                 (1)

Equivalently, no single value on the nonidentity mth roots of unity is attained r times by the truncated harmonic polynomial (vary c). This is independent of m's prime factorization, p's splitting type, the selected value, and GRH. In particular there are at least three distinct critical values in this characteristic. The latter bound is not an asymptotic improvement over Stepanov.

### 1. Exact reciprocal-complement interpolation

Here f'=G, and G is squarefree because p>m. Each common root is therefore exactly double in f, so the ordinary degree bound is r. Assume equality. Let Q be the monic gcd, H=G/Q, both degree r. The monic factorization gives

    m f(X) = Q(X)^2 (X-a).

Set C(X)=X^r H(1/X)=sum_(j=0)^r c_j X^j, so c_0=1 and S=C(1)=H(1) is nonzero (1 is not a root of G). For every nonidentity mth root z, f(z) C(z^(-1))=0. For 1<=i<=r, sum this equality after multiplying by z^(-i). Orthogonality of all mth roots gives, for 1<=k<=m-1,

    sum_(z!=1,z^m=1) f(z) z^(-k) = m/k - f(1).

As 1<=i+j<=2r=m-1, writing h=f(1)/m and u_j=c_j/S we obtain

    sum_(j=0)^r u_j/(i+j) = h,  i=1,...,r;
    sum_j u_j=1.

Define D(Y)=prod_(j=0)^r (Y+j), P(Y)=sum_j u_j D(Y)/(Y+j). Then P is monic of degree r, and P-hD vanishes at 1,...,r. Comparison of the two highest coefficients yields exactly

    P(Y)-hD(Y)=(-hY+v) prod_(i=1)^r(Y-i),
    v=1-h r(r+1).

This identity remains valid when h=0. Evaluating at Y=-j and using D'(-j)=(-1)^j j!(r-j)! gives

    u_j=(-1)^(r-j)(v+hj)(r+j)!/((j!)^2(r-j)!).

At j=0, u_0=1/S !=0, hence v !=0. Put t=h/v. After dividing by u_0,

    c_j=(-1)^j(1+jt) prod_(i=0)^(j-1)(r(r+1)-i(i+1))/(j!)^2.       (2)

For r<j<=6 the product includes a zero, so (2) still gives the coefficient zero. All relevant factorials are units since p>m>=7. This interpolation uses the actual harmonic coefficients; it is not a generic abstract squareclass model.

### 2. Constant obstruction from coefficients 2 through 6

Reciprocating the factorizations and using self-reciprocity of G gives the exact polynomial identity

    C(X)^2 (1-X)^2 m X^m f(1/X) = (1-aX)(1-X^m)^2.

Since m>=7, coefficients X^j, j=2,...,6 on the left vanish. In these degrees m X^m f(1/X) has coefficients m/(m-j), independent of the constant term c. With indeterminates N,t define

    R=(N^2-1)/4,
    C_j=(-1)^j(1+jt) prod_(i=0)^(j-1)(R-i(i+1))/(j!)^2   (C_0=1),
    F_j=N/(N-j)  (F_0=1),
    q_j=[X^j] (sum_(k=0)^6 C_k X^k)^2 (1-X)^2 (sum_(k=0)^6 F_k X^k).

For j=2,3,4,5,6 multiply q_j by, respectively,

    32(N-1)(N-2),
    576(N-1)(N-2)(N-3),
    73728(N-2)(N-3)(N-4),
    3686400(N-2)(N-3)(N-4)(N-5),
    176947200(N-2)(N-3)(N-4)(N-5)(N-6).

The resulting polynomials E_j are in Z[N,t], of degree <=2 in t. Each row A_j consists of coefficients of t^2,t,1. Saturation implies A_j(m)*(t^2,t,1)^T=0, hence every 3x3 determinant is zero. For I among (2,3,4), (2,3,5), (2,3,6), (2,4,5), (2,4,6), define D_I(N) as the primitive part of det(A_i:i in I)/(N^2-1)^3. This division is exact in Z[N]; the removed contents have only prime factors 2,3. These claims, and the following integer identity, are the fixed finite certificate in the companion checker:

    gcd_(I != (2,3,4)) |Res_N(D_(2,3,4),D_I)| = 2^378 * 3^80.     (3)

The certificate is computed from the displayed coefficient definitions by integer polynomial operations and four independent Bareiss Sylvester determinants, with comparison to SymPy's resultant. It uses no search over m,p and no conjecture about the resultants.

Since m is odd and p>m, p cannot divide m-1 or m+1 (the latter is even, and p>=11), nor any of the displayed denominators or removed contents. Consequently all five D_I have the common root N=m mod p. For each I the integer Sylvester resultant vanishes modulo p (the evaluation vector at m annihilates the Sylvester rows, also when degrees drop mod p). By (3), p divides 2^378*3^80, impossible. This proves (1).

## Applications to the actual Yamamura cancellation problem

Let n=s^2 be odd, A=L F_n, L=lcm(1,...,n), R_d=Res(Phi_d,A). For p>n and d>1|n, let a_d be the number of distinct singular Frobenius orbits in Phi_d and f_d=ord_d(p). Since A differs from F_n by a unit and G_n is separable, the actual first Smith layer satisfies

    sum_d b_d(1) = sum_d f_d a_d = deg gcd(F_n,G_n) <= (n-3)/2.

Thus all actual large-prime Smith layers in #397 have total rank at most (n-3)/2; the bound can be intersected with #430's stronger asymptotic bound. If disc(F_n) is square, write w_d for the number of singular orbits in Phi_d whose exact valuation depth is odd. The sum W=sum_d f_d w_d is even: its parity is the parity of the actual total norm valuation, since residue degrees are f_d and the prefactor n L^(1-n) is square. Since r is even for odd square n, W<=r-1 implies W<=r-2=(n-5)/2. This removes the previously permitted saturated even-row profiles with total odd-depth population r. It does not force W to be nonzero or odd. If actual measured odd-depth population exceeds the even-row bound, that p is a discriminant witness.

For p<=n, leading digit m odd >=7, the leading normalized factor is H_m(X)^(p^e) as in #202/#396. Among nonidentity tame roots whose conductors divide m, the number of singular geometric roots is at most (m-3)/2 by (1) with c=0. This applies to any subset of such conductors and does not depend on the wild shells. Each nonidentity origin of odd wild valuations in #396 must be singular (conditional on that paper local formula); count the origin once across all shells. No claim for nonexact image fibres v!=1 or the identity fibre. This tightens the relevant support budgets, not the exact local valuation computation.

## Strict comparisons and limitations

- Actual polynomial n=25,p=1901: p splits all 25th roots. F_n(798)=0 and 798^25=(-25)^25 mod p, so #426's residual-root necessary condition does not rule out saturation. #430's displayed bound is 16, ordinary capacity 12; (1) gives 11, and under global square the odd-depth population is <=10. Direct actual gcd is 1.
- Hard n=49,p=197: p splits all 49th roots. F_n(19)=0 and 19^49=(-49)^49 mod p, so #426's filter again passes. #430's displayed bound and ordinary capacity are both 24; (1) gives 23, or 22 for even odd-depth population. Direct actual gcd is 1. These are strict exclusions in the capacity relaxation, not new actual positive support rows or newly solved degrees. No dominance over exact gcd or optimized Stepanov bounds is asserted.

The new theorem is uniform but only excludes maximal-capacity configurations. For large n, #430's sublinear cap is much stronger than (1). In particular split pairs, low population and all-even profiles remain possible; the theorem does not establish a universal witness, a useful uniform bound on the entire collision mass, or a new degree frontier. This is not a complete proof and does not close an obligation on the selected route (no active route yet). The first mathematical gap remains a pointwise contradiction for every residual degree, not another fixed-prime valuation formula.

## Verification and handoff

Local Python 3.13.5 / SymPy 1.14.0: PASS exact polynomial certificate (3), independently evaluated via four integer Bareiss Sylvester determinants versus SymPy's resultants; PASS 1152 direct modular gcd controls (29 nonempty) and two strict comparisons above. No finite degree census is used to prove (1). Lean 4.36.0/Mathlib now contains `Yamamura.Research.CauchySaturation`: kernel-checked arithmetic cores for the fixed four-resultant Bezout certificate, the exclusion of every common prime divisor larger than `3`, and the strict odd-capacity drop. The reciprocal-complement interpolation, the construction of the Sylvester rows from that interpolation, and the actual Smith-layer bridge remain unformalized. Local verification: PASS exact Python certificate and controls; PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). No Target/Result/graph/STATUS/route/workflow/verifier changes.

Replay:
    python3 Yamamura/Research/check_cauchy_saturation.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## Lean verification status

`Yamamura.Research.CauchySaturation` now compiles under Lean 4.36 and is kernel-checked: the exact four-resultant Bézout certificate `∑ bezout·resultant = 2^378·3^80` (kernel-reduced integer arithmetic) and the prime incompatibility `p prime, p > 3 ⇒ p ∤ 2^378·3^80` — the fixed integer certificate of the saturation obstruction. Registered as graph node `cauchy-saturation-input`. Reciprocal-complement interpolation and the actual Smith bridge remain unformalized.
