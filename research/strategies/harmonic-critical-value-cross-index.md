# Global cross-index obstruction for actual harmonic critical-value cancellation

Refs #1 (target/exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7542565523), #231/#234/#235/#238/#239/#247/#251/#253/#254/#255/#256, latest #257–#259. Primary role: mathematical research. Candidate prose proof, not a complete proof or a new finite degree frontier.

## Concurrent review and narrowed delta

At the initial latest-PR snapshot the latest was #259. After opening this PR, #260–#269 were listed. In particular #262 independently established the ordinary cross-index, the same global cut and a stronger depth-population estimate (and oddness via mod-2 injection). #268 independently gives the sharper, exact valuation content of the scalar-twisted product; it can remove false positives of the ordinary cross-index. Credit #262 for the overlap in sections 1–2 and #268 for the stronger collision-content refinement. The distinct contributions here are the harmonic integral proof of archimedean injectivity and divided-difference bound, ratio-order denominator stripping and explicit height estimate (5), the good-index Frobenius uniqueness consequence, and the exact n=441,p=434827 certificate. The latter is not new degree coverage, and no priority claim is made for the overlapping index theorem. The quantitative estimate still does not settle the universal nondivisibility obligation.

## 1. Notation and a global critical-value index

Let n>1 be odd, L=lcm(1,...,n), F_n(X)=1+sum_{k=1}^n X^k/k, A=L F_n, Q=(X^n-1)/(X-1). For d>1 dividing n let Z_d be the primitive dth roots, R_d=prod_{z in Z_d} A(z). For odd square n, disc(F_n)=n L^(1-n) prod_d R_d; the scalar is a rational square. The R_d are positive and nonzero (conjugation and monomial reduction at 2). Define the integral harmonic polynomial H=A-L. For every integer shift t put

    T_d(Y)=prod_{z in Z_d}(Y-H(z)), R_d(t)=prod_{z in Z_d}(t+H(z)).
    T(Y)=prod_d T_d(Y).

Thus R_d(L)=R_d; the monic polynomials T_d are integral by Galois invariance. Since phi(d) is even, R_d(t)=T_d(-t).

**Injectivity lemma (actual harmonic evaluations).** All H(z) for z^n=1, z!=1 are distinct. Indeed, for any nth root z!=1,

    F_n(z)=1+integral_0^1 (1-u^n) z/(1-uz) du.

This follows by integrating the finite geometric series. For real c=Re z, the real part of z/(1-uz) is (c-u)/(1-2uc+u^2), whose derivative in c is (1-u^2)/(1-2uc+u^2)^2>0 for 0<=u<1. Integration gives strictly increasing real part of F_n as a function of c on the nonidentity unit roots. Equal real parts therefore imply that the roots coincide or are complex conjugates. The imaginary part of F_n(z) is Im(z) times the strictly positive integral of (1-u^n)/|1-uz|^2. Odd n excludes -1, so distinct conjugates have opposite nonzero imaginary parts. This proves injectivity (and applies equally to H and A).

Put B=Z[X]/Q. The powers 1,H,...,H^(n-2) are Q-linearly independent in B tensor Q by the Vandermonde determinant. Their integral change-of-basis matrix from 1,X,...,X^(n-2) has nonzero determinant, of absolute value I=[B:Z[H]]. In particular

    disc(T)=disc(Q) I^2,
    I=|prod_{z<w} (H(z)-H(w))/(z-w)|,

where an arbitrary fixed ordering of the n-1 roots is used. This is an order index, not the index of a field of degree n-1: B is generally a product algebra over Q.

For two different conductors d,e define

    C_(d,e)=prod_{z in Z_d, w in Z_e} (H(z)-H(w))/(z-w),
    D_(d,e)=prod_{z in Z_d, w in Z_e} (z-w)=Res(Phi_d,Phi_e).

Both are nonzero rational integers: the divided difference of H belongs to Z[X,Y], and the indexed pairs are Galois invariant. Up to the conventional resultant sign (which has no effect here),

    Res(T_d,T_e)=D_(d,e) C_(d,e).

The same divided-difference formula for unordered pairs within each Z_d gives an integer I_d in absolute value, the index in Z[X]/Phi_d. Grouping pairs proves I=(prod I_d)(prod_{d<e}|C_(d,e)|). For p not dividing n every difference of distinct nth roots is a p-adic unit, so p does not divide D_(d,e). These integers are independent of the constant shift t.

## 2. All-depth block collision theorem

Let S,T be disjoint nonempty sets of conductors, U_S(t)=prod_{d in S} R_d(t), U_T(t)=prod_{e in T} R_e(t), C_ST=prod_{d in S,e in T} C_(d,e), D_ST defined similarly. For nonzero U_S(t),U_T(t),

    gcd(|U_S(t)|,|U_T(t)|) divides |D_ST C_ST|.                    (1)

In particular for every prime p not dividing n,

    min(v_p(U_S(t)),v_p(U_T(t))) <= v_p(C_ST).                  (2)

Proof: embed the cyclotomic splitting field in an algebraic closure of Q_p, normalizing v(p)=1. For z,w in the two blocks put a_z=v(t+H(z)), b_w=v(t+H(w)), which are nonnegative. The ultrametric inequality gives v(H(z)-H(w))>=min(a_z,b_w). For finite nonnegative lists,

    sum_(z,w) min(a_z,b_w) >= min(sum_z a_z,sum_w b_w).

Indeed sum_w min(a_z,b_w)>=min(a_z,sum_w b_w), and apply the same elementary inequality to the other list. Summing over all pairs proves (1) at every prime, including ramified primes and arbitrary singular depths. At p not dividing n the root differences have valuation zero, which proves (2). No assumptions about Frobenius order, splitting, bands, or independence of actual norm factors occur.

**Global square-hypothesis consequence.** Write sf_B(M)=prod_{p not dividing B, v_p(M) odd} p for the squarefree kernel outside primes dividing B. For a partition S,T of all nonidentity conductors, if prod R_d(t) is a nonzero square, the two block valuation parities coincide. Hence

    sf_n(U_S(t)) divides |C_ST|.                               (3)

Equivalently, remove from U_S(t) the full support of n*C_ST by gcd saturation; if the remaining integer is nonsquare, the entire actual product is nonsquare. More sharply, a prime outside n for which the common block valuation is odd must consume at least one unit of the cross-index valuation. This constrains **all integer shifts using the same finite collision integer**. At t=L it is an actual-discriminant obstruction for every odd square n.

There is also a global simultaneous budget: if the actual product is square, for each p not dividing n pair the distinct conductors for which v_p(R_d) is odd. Every pair consumes one valuation in its C_(d,e), by (2). Thus

    sqrt(prod_d sf_n(R_d)) divides prod_{d<e}|C_(d,e)|.         (4)

The integer square root on the left exists under the square hypothesis. The identical statement holds with any larger excluded support, e.g. L. This is a bound on the total global odd-valuation mass, not a bound on the number of roots at a particular nonsplit prime.

At any p not dividing n*I, H is injective on the nonidentity nth roots over the algebraic closure of F_p (the divided-difference product is a unit). For any integer t, at most one of these roots maps to -t. If one does, Frobenius fixes it by uniqueness: it lies in F_p. In particular, outside n*I every prime divisor of R_d(t) is completely split in Q(zeta_d), belongs to no other R_e(t), and a single lifted root accounts for its valuation. Thus a completely split prime outside the index can be an odd-valuation witness, whereas a nonsplit divisor of an actual norm must be supported on the index or n. This is an actual-value restriction, not the order-only support model of #255.

## 3. Removing the constant and canceled denominators; quantitative version

For a pair z,w let r=ord(z/w)>1, so r divides n. Set

    L_r=lcm {k: 1<=k<=n, r does not divide k},
    E_r(X,Y)=sum_(1<=k<=n, r not dividing k)
                   (L_r/k) sum_(j=0)^(k-1) X^(k-1-j) Y^j.

This is an integral polynomial. Terms with r|k vanish in the evaluated divided difference, hence

    (H(z)-H(w))/(z-w)=(L/L_r) E_r(z,w).

Grouping pairs by r gives Galois-invariant integral products of E_r(z,w), all nonzero by the injectivity lemma. Their product is a reduced cross-index C'_ST; C_ST/C'_ST is the explicit product of positive integers L/L_r over the cross pairs. Since every prime in L is <=n, for p>n one has v_p(C'_ST)=v_p(C_ST). Thus (2)–(4) outside primes <=n hold with C' instead of C, with no evaluation of the complementary R_e required.

There is a direct archimedean bound that uses actual harmonic coefficients. Subtract the two integral formulas from section 1 and divide by z-w to get

    (F_n(z)-F_n(w))/(z-w)
       = integral_0^1 (1-u^n)/((1-uz)(1-uw)) du.

Cauchy–Schwarz gives absolute value <=sqrt(K(z)K(w)), where K(z)=integral_0^1 (1-u^n)/|1-uz|^2 du. For z=e^(i theta) with 0<theta<pi, omitting 1-u^n gives K(z)<=(pi-theta)/(2 sin theta)<=pi/(2|1-z|); conjugation gives the same bound for negative arguments. The last inequality follows from sin x>=2x/pi on [0,pi/2] with x=(pi-theta)/2. Therefore, writing a=sum_{d in S}phi(d), b=sum_{e in T}phi(e),

    |C'_ST| <= (prod_{cross pairs z,w} L_ord(z/w)) (pi/2)^(ab)
              / ((prod_{d in S} Phi_d(1))^(b/2)
                 (prod_{e in T} Phi_e(1))^(a/2)).              (5)

This follows by multiplying the individual inequalities and using prod_{z in Z_d}|1-z|=Phi_d(1)>0. It supplies an explicit global upper bound on the common valuation mass at p>n via (2), and on the squarefree kernel in (3) outside L. It is not known to be small enough to prove a universal contradiction: the number of cross pairs can be large. In particular we do not replace an unproved lower bound on actual squarefree kernels by an estimate of the sizes of R_d.

## 4. Exact hard-quarter split-prime example

n=441=21^2 satisfies 384<=n<448. Take p=434827, r=191921 in F_p. Trial division proves p prime; r^441=1, r^147=327585 and r^63=96628, so r has order 441. The unique Hensel lift modulo p^2 is r'=44996524708. Evaluating F_n at its 440 nonidentity powers modulo p^2 gives 440 distinct residues modulo p; the only zero residue occurs at exponent j=2 (order 441), with

    F_n((r')^2) mod p^2 = 131743014806 = p*302978.

Hence p is outside the entire index I and has valuation exactly one in the true R_441, with valuation zero in every other factor. The rational square scalar in the discriminant does not affect parity. This illustrates the index criterion even at a completely split prime, not new degree coverage (#247 already establishes n=441). It also verifies that the cross-index can be a unit at a genuine witness. The checker uses F_n rather than H because their values differ by an invertible affine transformation mod p.

## 5. Relative traces and remaining obligation

For q|n, n=q m, the exact full-fiber trace identity is

    sum_{x^q=y} F_n(x) = q-1+F_m(y).

Indeed the sum of x^k over the q roots is zero unless q|k, when it is q*y^(k/q). If y is primitive of order d/q and q divides d/q, all q lifts are primitive dth roots. If q does not divide d/q, subtract the single lift of order d/q, namely y^u with qu=1 mod d/q, to obtain the primitive relative trace. This is the harmonic specialization of the monomial trace in #247, not a new norm recursion. The trace alone does not control squareclasses of relative norms, so it does not justify induction on s.

#234/#235/#239 give exact gcd-free or complementary support tests at the particular shift. The cross-index here is an additional, shift-independent necessary condition expressed in differences of actual harmonic evaluations, with an all-depth gcd bound and a global budget. It may be weaker than a computed exact complementary gcd at a fixed shift. #251/#253/#254/#255 constrain local fiber degrees; (1) applies even when the degree is one. #256 proves actual odd/odd local cancellation; such primes necessarily divide the relevant cross-index (or n), fully consistent with this theorem.

The precise remaining task is to show, for every hard-quarter n, that some block's actual sf_n(U_S(L)) is not supported to the required parity on C_ST, or to use another unit-character obstruction. Neither the index being nonzero nor estimate (5) guarantees this. The theorem does not exclude complete cancellation at primes dividing the cross-index. No complete proof, refutation, or universal witness claim. No proof graph change because main is still in exploration with only target open.

## Verification / handoff

Exact Python 3.13.5 arithmetic for the n=441 witness was executed locally (trial primality, order, Hensel lift, 440 evaluations, uniqueness and quotient). The companion standalone checker records the same arithmetic. Lean 4.36.0 now contains `Yamamura.Research.HarmonicCriticalValueCrossIndex`: kernel-reduced exact split-prime scale/congruence, seed-root modular order certificates, valuation-one zero arithmetic, and certificate dimensions. The integral divided-difference polynomial, Vandermonde index factorization, ultrametric min-sum inequality, injectivity proof, archimedean bounds, and uniform nondivisibility obstruction remain unformalized. Local verification: PASS exact Python checker (`n=441,p=434827`, 440 distinct values, unique valuation-one primitive zero); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). First remaining formal obligation: integral divided-difference polynomial and Vandermonde index factorization, then the ultrametric min-sum inequality (2). Injectivity uses the stated integral identity and real part monotonicity, or an independent algebraic proof if more convenient. First unresolved mathematical goal: uniform nondivisibility in (3) for at least one block, or a quantitative bound stronger than (5) paired with an actual squarefree-kernel lower bound.

Replay:
    python3 Yamamura/Research/check_harmonic_critical_value_index.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

No Target, Result, graph, active route, toolchain or verifier edits. Keep candidate status.
