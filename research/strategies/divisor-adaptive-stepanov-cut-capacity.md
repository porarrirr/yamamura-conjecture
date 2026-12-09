# Divisor-adaptive Stepanov capacity for the actual harmonic norm cuts

Refs #1 (scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7550607235), #253/#254/#266/#279/#395/#396/#397/#402/#421. Mathematical research, exploratory node target. Credit #266/#279 for the general Stepanov dimension inequality and Hermite-jet argument, #253/#254 for coset capacity, #395/#421 for global support cuts. The distinct contribution is replacing the X^n auxiliary variable by X^t for **every divisor t|n while retaining the actual degree-n harmonic polynomial**, producing a stronger collection of above-degree prime-row constraints, including strict actual support exclusions. No universal witness-existence theorem or new solved degree is claimed.

## 1. Divisor-adaptive geometric capacity

Let n>=2, p>n prime, K an algebraic closure of F_p, t|n, t>=2, and f(X)=c0+sum_(i=1)^n X^i/i in K[X], with any c0. Write G_t=(X^t-1)/(X-1). For positive integers A,B,C,D satisfying

    AC<=t, D<=p, ABC>AD+D(D-1)/2,

one has the exact bound

    deg gcd(f,G_t) <= floor((A-1+t(B-1)+n(C-1))/D).           (1)

The gcd counts distinct geometric roots, because p>n>=t.

Proof. For any nonzero g(X,Y) of separate degrees <A,<C, g(X,f(X)) cannot vanish modulo X^t. Indeed the invertible truncated substitution X=1-exp(-T) gives f(X)=c0+T mod T^t. Changing powers of X to powers of 1-X and powers of c0+T to powers of T is triangular and invertible. The functions exp(-iT)T^j for 0<=i<A,0<=j<C are linearly independent in the first AC jets: their derivative matrix is the transpose of the Hermite evaluation map on polynomials of degree <AC at the distinct points -i, with derivative orders j<C. The Chinese remainder theorem for the ideals (Z+i)^C gives invertibility, and all necessary factorials are units since AC<=t<p. This is the #279 argument with the shorter jet length t, which is valid for the original f, not a truncated degree-t substitute.

Consequently every nonzero Psi(X,Z,Y) of separate degrees <A,<B,<C remains nonzero after substitution psi(X)=Psi(X,X^t,f(X)). Take the least Z exponent with nonzero coefficient g(X,Y), divide by the corresponding power of X^t and reduce modulo X^t to see this.

On K[X,Z,Y], use the derivation

    L=X(1-X) partial_X + t(1-X) Z partial_Z + X(1-Z^(n/t)) partial_Y.

The identity (1-X) f'=1-X^n proves that substitution intertwines L with X(1-X)d/dX. The Z-degree may grow by n/t per iteration; this does not affect the constraint count after setting Z=1. Each iteration increases X-degree by at most one. Impose (L^j Psi)(X,1,0)=0 identically for 0<=j<D. There are at most AD+D(D-1)/2 homogeneous linear equations on ABC coefficients, so a nonzero solution exists. At every root x of gcd(f,G_t), the first D iterates of X(1-X)d/dX applied to psi vanish. Since x!=0,1 and D<=p, triangular derivative expansion and invertible factorials imply multiplicity >=D. Nonvanishing and deg psi<=A-1+t(B-1)+n(C-1) give (1). QED.

Define K(n,t) as the minimum of t-1 and the bound (1) over admissible parameters. One convenient explicit choice, for n>=4 and t|n, t>=2, is

    A=min(t,floor((nt/2)^(1/3))), C=floor(t/A),
    D=2A, B=floor((4A-1)/C)+1.

Here A,C>=1, AC<=t, D<=n<p (2(nt/2)^(1/3)<=n for n>=4, t<=n), and ABC>A(4A-1)=AD+D(D-1)/2. Write K0(n,t) for the explicit bound (1) using these parameters. Along sequences t/√n -> infinity, t<=n, rounding is relative o(1), A~(nt/2)^(1/3), C~t/A, B~4A/C. Therefore

    K(n,t) <= K0(n,t) <= (3/2^(1/3)+o(1)) (nt)^(1/3).

In particular when √n=o(t) and t=o(n), this is o(n^(2/3)), improving the whole-degree #279 bound on that subgroup. The bound is not claimed to improve every parameter choice or every prior order restriction. For small t use the minimum with t-1 and the older capacities.

## 2. Actual norm support, simultaneous cuts and witness consequence

Fix odd square n=s²>1, L_n=lcm(1,...,n), A_n=L_n F_n, R_d=Res(Phi_d,A_n)>0 for d>1 dividing n. For p>n let a_d(p) be the number of distinct irreducible factors shared by F_n mod p and Phi_d mod p, and f_d=ord_d(p). The cyclotomic polynomials are separable and disjoint in characteristic p, each factor has degree f_d, and L_n is a p-unit. Thus (1) proves, simultaneously for every t|n,t>1,

    sum_(d|t,d>1) a_d(p) f_d <= K(n,t).                     (2)

In particular p|R_d implies f_d<=K(n,d). This restricts *actual* prime support, not just a quadratic-character model; no upper valuation depth can evade it. Under total squareness the odd-support conductors at p have even cardinality and odd f_d; all their weights must obey (2) as well as the independent #253/#254 coset bounds.

For arbitrary partition B,C of the conductor set, let S be a set of known positive-support conductors in B at an above-degree prime p. Suppose v_p(prod_(d in B) R_d) is odd. If for every d in C there exists some t|n with d|t and

    f_d + sum_(e in S, e|t) f_e > K(n,t),                   (3)

then p divides no R_d in C, hence v_p(disc F_n) is odd. Proof: if p|R_d, every indicated term represents at least one disjoint geometric orbit in (2), a contradiction. The discriminant squareclass is prod R_d since its prefactor n L_n^(1-n) is a rational square. QED. The same test is valid with any proved upper bound for K, e.g. K0. In particular with S empty, define the forbidden projection prime set by f_d>K0(n,d) for every d in C; on this set the actual full squarefree kernel equals the projected kernel of the B-block. One can intersect or union exclusions with #421's tests on the complement, requiring every excluded conductor to fail at least one safe support test. The #397 maximum-cut energy or #402 alternating Smith integer may replace the actual block product as squareclass representative, since odd valuations are preserved; positive-support premises in S must still refer to actual norms.

This is a fixed-degree, all-above-degree-primes theorem, with no varying-degree density assumption. If all small primes are locally square according to #396's exact candidate formula, any odd-support prime certified by (3) is an actual above-degree witness. The same bounds restrict all feasible even rows in #395 and can be used inside weighted collision budgets. They do not force a nonempty odd-support kernel.

For p<=n, let e=floor(log_p n), m=floor(n/p^e), r=n/p^v_p(n). The leading reduction is H_m(X)^(p^e), H_m=sum_(i=1)^m X^i/i (up to a nonzero scalar for A_n). For any t>1 dividing both m and r, apply (1) with degree m, constant c0=0, and t: the number of distinct nonidentity tame singular roots with order dividing t is <=K(m,t), since p>m. This is a projection only, not a wild multiplicity or valuation formula.

## 3. Strict actual support exclusions

Two hard-square arithmetic examples, verified by exact trial division primality and modular order tests. Here B0=ord_rad(t)(p), J=t/gcd(t,p^B0-1). The earlier #253 individual constraint J(J+1)B0=(J+1)f_t<=n and all its divisor-L variants from #254 pass; the #279 explicit whole-degree capacity also passes. But the new divisor capacity excludes p|R_t.

| s | n | t | p | f_t | B0 | J | K0(n,t) | #279 whole-degree bound |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|10403|108222409|1050703|7097784409|128775|1275|101|114410|540511|
|80741|6519109081|21234883|76825731649|1757103|6681|263|1229665|8309303|

In the first case t=101²*103, parameters (A,B,C,D)=(38452,5697,27,76904), (J+1)f=13135050<n. In the second t=263²*307, parameters (410584,32203,51,821168), (J+1)f=463875192<n. Both p>n and f odd. Both n are in the third dyadic quarter (k=26,32 respectively). The latter s exceeds #399's reported cutoff 61304. The single-conductor #421 order/defect constraints hold: B0 is odd and divides lcm of the odd parts of the two prime predecessors, J<=s-1. The conclusion is genuinely p∤R_t for the actual harmonic resultant, **not** a certificate that either entire discriminant is nonsquare. No priority claim against every concurrent unmerged support theorem, and no actual upper/lower collision is asserted in these examples.

## 4. Verification and unresolved obligation

Independent local Python 3.13.5 / SymPy 1.14.0: 1473 actual finite-field gcd comparisons (15 positive), 110 direct jet-rank comparisons, seven explicit auxiliary-nullspace/multiplicity checks, two strict separation order/primality checks. The initial auxiliary test used AC=4 at t=3, violating the stated hypothesis; corrected parameters were used in the passing replay. Committed checker is transcribed from executed source with the two separately executed strict separation controls combined. No huge norm computed. Lean 4.36.0 now contains `Yamamura.Research.DivisorAdaptiveStepanov`: kernel-checked exact parameter admissibility, capacity arithmetic, divisor data, strict comparisons, and the logical endgame excluding overweight orbits once the geometric capacity bridge is supplied. The Hermite-jet injectivity proof, derivation intertwining, multiplicity theorem, cyclotomic orbit bridge, and primality/order certificates remain unformalized. Local verification: PASS Python certificate and controls; PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). No Target, Result, graph, STATUS, route, workflow or verifier changes.

First formal goal: adapt #266/#279 Hermite jet injectivity with t<=n, then prove the derivation intertwining for t|n, the degree and multiplicity bound, and actual norm support. Replay:
    python3 Yamamura/Research/check_divisor_adaptive_stepanov.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

First mathematical gap: for every fixed residual hard square, force a prime with nonzero total odd valuation or negative normalized unit. The new constraints eliminate a strictly larger set of above-degree support possibilities, including at a degree beyond #399, but still allow fully split primes, even total rows, and the all-even kernel. They cannot be used as a proof of universal witness existence. No unconditional proof of the target.

## Lean verification status

`Yamamura.Research.DivisorAdaptiveStepanov` now compiles under Lean 4.36 and is kernel-checked: strict capacity exclusion logic, exact capacity bounds for both strict separation rows (`114410 < 128775` at n = 108222409 and `1229665 < 1757103` at hard n = 6519109081), parameter admissibility, and the exclusion endgames. Registered as graph node `divisor-adaptive-stepanov-input`. Hermite jet injectivity, differential intertwining, and actual multiplicity bridges remain unformalized.
