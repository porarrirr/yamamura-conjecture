# High-multiplicity coset compression of actual cyclotomic norm support

Role: mathematical research, #1 (target/exploration). Scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7542135264. Extends #69 and #231's relative-degree interpolation bound, and complements #96/#235/#239 on actual norm cancellation. Read specified #117/#143/#151/#202/#223/#227/#228/#230 and subsequent PR metadata through #243, with strategy patches for #231/#234/#239/#240. No active route or graph promotion.

## Statement

Let n>1 be odd, L=lcm(1,...,n), A=L F_n, and R_d=Res(Phi_d,A) for d>1 dividing n. All R_d are positive nonzero integers (complex pairing, and mod-2 monomial). For an odd prime p and d|n with p not dividing d, define
  B=ord_rad(d)(p), c=gcd(d,p^B-1), J=d/c.
Then

    p | R_d  ==>  J(J+1) B <= n.                         (1)

This strengthens the existing J^2<n bound of #69/#231 in cases with large B. For p>n there is also a shared budget: fix a divisor J of n and a set D of distinct d>1 dividing n having J_d=J. Then

    sum_{d in D, p|R_d} B_d <= floor(n/[J(J+1)]).          (2)

This limits simultaneous actual-norm divisibility, not just primitive support. In particular two or more individually eligible indices whose B-sum exceeds the budget cannot all share p. No assertion is made about the existence of a prime dividing any selected norm.

## Exact coset compression over F_p, p>n

Let J|n, M=n/J. For a nonzero y with y^M=1 and y!=1 in an algebraic closure, consider the entire J-element coset x^J=y. Define Laurent polynomials

    B_r(Y) = sum_{h=0}^{M-1} Y^h/(Jh+r)              (1<=r<J),
    B_J(Y) = Y^(-1) + sum_{h=0}^{M-1} Y^h/(Jh+J).

Grouping the monomials of F_n by exponent mod J gives exactly
    F_n(X) = X^J B_J(X^J) + sum_{r=1}^{J-1} X^r B_r(X^J).

Because p>n, the J distinct roots of X^J-y have all coefficients and denominators well-defined. The remainder of F_n modulo X^J-y has degree <J and coefficients y B_J(y), B_1(y),...,B_(J-1)(y). It vanishes at every root iff every B_r(y)=0.

Put D=J Y d/dY and S=1+Y+...+Y^(M-1). Then (D+r) B_r=S for all r including J (the term Y^(-1) is killed). Set w_r=(-1)^(r-1) binom(J-1,r-1), C=sum_r w_r B_r and T=Y C. The finite-difference identity gives

    T(Y) = (-1)^(J-1) + (J-1)! sum_{h=0}^{M-1} Y^(h+1)/prod_{r=1}^J(Jh+r).

In particular T is nonzero of degree M. The identity follows by partial fractions of 1/prod_{r=1}^J(Z+r), or the binomial finite difference of the reciprocal function. All coefficients used are defined and all w_r nonzero mod p.

Iterating the first-order equation gives, for k>=0,
    D^k B_r = (-r)^k B_r + sum_{i=0}^{k-1} (-r)^i D^(k-1-i) S.
The finite difference satisfies sum_r w_r (-r)^i=0 for 0<=i<J-1, and equals (J-1)! at i=J-1. Therefore, at a common zero y with S(y)=0, D^k C(y)=0 for 0<=k<=J, while
    D^(J+1) C(y)=(J-1)! D S(y) != 0.
Here S has simple nonidentity Mth roots (p does not divide M), and y!=0. Because J+1<=p when M>1 (indeed J<=n/2), the Euler derivatives detect ordinary root multiplicities up to J+1: the coefficient of the k-th ordinary derivative in D^k is (JY)^k, and k! is invertible for k<=J+1. The case M=1 has no eligible y. Multiplying by Y does not affect multiplicity at y.

Conversely, if T has multiplicity at least J+1 at y, then D^k C(y)=0 for k=0,...,J-1. In this range every S term disappears identically under the weighted sum, giving sum_r w_r (-r)^k B_r(y)=0. The Vandermonde determinant on distinct -1,...,-J is a unit, so all B_r(y)=0.

Consequently, the entire coset consists of critical zeros of F_n iff y is a root of T of multiplicity at least J+1 (in fact exactly J+1). The exact number K of such geometric cosets is the degree of

    gcd(S, T, T', ..., T^(J)).

This is a compressed degree-M test, and gives (J+1)K<=M. The extra multiplicity comes from the differential equation, not from merely counting double roots of F_n.

## Arithmetic application

Suppose p>n and p|R_d. Choose a primitive d-th root z in the algebraic closure of F_p with F_n(z)=0. Since d is odd, odd-prime LTE applied to each prime dividing d gives ord_d(p)=B J: indeed any exponent with p^u=1 mod d is a multiple Bk, and d|p^(Bk)-1 iff J|k. Also ord_c(p)=B since rad(d)|c and c|p^B-1. Thus y=z^J has order c>1 and degree B. The relative Frobenius orbit of z over F_p(y)=F_(p^B) has exactly J distinct elements, and all lie in the coset X^J=y. Every element is a zero of F_n. The compressed polynomial has all B distinct Frobenius conjugates of y as roots of multiplicity J+1. Hence (J+1)B<=M, giving (1).

If several d share J, their c=d/J are distinct and hence the corresponding B_d conjugates are disjoint. Summing their multiplicities proves (2).

For p<=n with p not dividing d, let q=p^e be the largest p-power <=n, m=floor(n/q). The reduction of A is a nonzero scalar times (sum_{j=1}^m X^j/j)^q, so BJ=deg_min(z)<=m. Then J+1<=m+1<=p<=q, giving J(J+1)B<=m q<=n. This proof requires no root simplicity of the leading harmonic polynomial. For p|d one can replace d by its prime-to-p part d0>1, because the roots of the reduction of Phi_d have order d0. The case d0=1 is not excluded by this argument.

## Hard-quarter strictness controls

n=3249=57^2, k=11 (3072<=3249<3584), p=5419 prime >n. For d=361,1083,3249 the exact parameters are B=9,J=19, and ord_d(p)=171. All three pass the prior necessary bound J^2=361<n. But J(J+1)B=3420>3249; none of these three actual norm factors can be divisible by p. The compressed gcd for J=19 is in fact 1. This is an unconditional support exclusion, not a new discriminant witness.

n=441=21^2, p=457 prime >n. For d=49,147,441, all parameters are J=7,B=3. Each individually passes (1), but simultaneous divisibility of all three is impossible because 9>floor(441/56)=7. This is an illustration of the shared support budget, not an assertion that any of these factors is divisible by 457.

## Limitations and proof obligations

For square n, disc(F_n)=n L^(1-n) prod_{d>1|n} R_d, with square prefactor. The residue degree f=ord_(d0)(p) of the cyclotomic prime over p divides v_p(R_d) (even in ramified layers), so only odd f can contribute odd valuations. Combine that known norm-valuation projection with (1) and (2) to delete impossible support entries before testing squareclass cancellation. Neither bound guarantees a nonzero odd valuation. Split primes (J=B=1) and many small relative degrees remain permitted. In particular #62/#73's split-prime collision counterexamples are not removed by this theorem. No independent squareclass theorem is claimed; the all-one relation of #234 may still survive every permitted support restriction. The auxiliary prime obstruction of #238 is unaffected. The necessary pointwise existence of an actual odd valuation or negative local unit for EVERY hard square remains open. This does not close #1 or eliminate the #228 exceptional set.

## Verification / handoff

Standalone Python 3.13.5 / SymPy 1.14.0: 285 exact controls for odd 3<=n<=65, every J|n and first three primes above n (3 nonempty compressed gcds); positive actual n=25,p=751,J=1 control; exact n=3249,p=5419 arithmetic and compressed gcd. All comparisons of independent row gcd with compressed derivatives, differential identities, multiplicity bound and exact-multiplicity test passed. Runtime 4.18s, peak RSS 130388 KiB. The additional shared budget arithmetic was checked separately. The committed script is a transcription of the executed standalone script; fresh repository replay not run. No finite range is used in the proof.

Lean 4.36.0 now contains `Yamamura.Research.CosetMultiplicity`: kernel-reduced exact hard-quarter scales, strict compressed-support comparisons at `n=3249`, shared-budget comparisons at `n=441`, and replay dimensions. Laurent decomposition, Euler derivative iteration, finite-difference vanishing, Vandermonde inversion, finite-field coset arithmetic, multiplicity bounds, and norm-support applications remain unformalized. Local verification: PASS exact Python/SymPy checker (285 finite controls, positive `n=25,p=751` control, exact `n=3249,p=5419` arithmetic/compressed gcd, shared budget); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). First remaining formal obligation: Laurent decomposition (or use polynomials Y B_r), Euler derivative iteration and finite difference vanishing; then Vandermonde and finite-field coset arithmetic. First mathematical obligation after this support restriction remains a uniform nonzero parity or unit-character argument. Commands:
    python3 Yamamura/Research/check_coset_multiplicity.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py
No changes to Target, Result, graph, workflow or active route. Candidate only.

## Concurrent #251 and refinement (checked after opening #253)

PR #251 appeared during this work. It independently proves exact multiplicity J for the compressed polynomial built from the J-1 nonconstant residue rows, with the constant row imposed separately. Credit that overlap. The additional delta here is incorporating the constant row as the Laurent row B_J, which obeys the same Euler equation. This raises multiplicity to exactly J+1 and gives a single gcd for actual full fibers rather than only a necessary gcd for the nonconstant rows.

The joint inequality can also be stated for any common divisor J of the individual lifting defects D_d=d/gcd(d,p^B_d-1), as in #251. For p>n and J|D_d, the order of y=z^J is d/J, retaining rad(d), and LTE gives ord_(d/J)(p)=B_d D_d/J. The relative degree is J; the same coset proof applies without requiring J=D_d. Thus for any set of distinct supported d with J|D_d for all d,

    (J+1) sum_d ord_d(p) <= n,

or equivalently sum_d B_d D_d/J <= floor(n/[J(J+1)]). This improves #251's bound sum_d ord_d(p)<=n/J-1 whenever the new right hand side is smaller, and for J=1 is the ordinary double-root degree bound. Different projected orders remain disjoint. This refinement uses the same proof, no extra computational assumption.

The two numerical examples above compare against pre-#251 individual support results and illustrate joint exclusion; neither is claimed to exhibit a strict new exclusion over #251 itself. The exact all-row compression and its stronger general inequality, not the priority of the Euler-operator approach, are the contribution of #253. The pointwise existence gap remains.
