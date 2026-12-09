# Mixed signed-Frobenius exponent symmetry in arbitrary leading bands

Scope: target/exploration, mathematical research. Extends the reciprocal pairing in #36/#37 to independent signs and Frobenius powers on different irreducible factors. Uses the local resultant bridge of #2/#151. This does not establish pointwise witness existence.

## Exact candidate theorem

Let p be odd prime, 1<m<p, e>=1, n=1 mod 4 with m p^e <= n < (m+1)p^e. Write H_m(X)=sum_{k=1}^m X^k/k in F_p[X], U_m=H_m/X, and suppose U_m(1)!=0. Factor m U_m=prod f_i^{b_i}, monic irreducibles, d_i=deg f_i, c_i=f_i(0) !=0. Let o_i be the multiplicative order of a root of f_i and L=lcm o_i. Define
C(t)=prod_i Norm_{F_{p^{d_i}}/F_p}((alpha_i^t-1)/(alpha_i-1))^{b_i}.
It is periodic modulo L (including t=0). For odd t, suppose u is a unit mod L and for every i there are epsilon_i in {+1,-1} and j_i>=0 with u=epsilon_i p^{j_i} mod o_i. Then
chi(C(ut))=chi(C(t)) * prod_{epsilon_i=-1} chi(c_i)^{b_i},
where chi is the quadratic character extended by zero. This requires t odd; an even-t extension without modifying the sign is false.

Proof: for each factor alpha^{ut}= (alpha^t)^{p^{j_i}} or its inverse. The field norm of alpha^{tp^j}-1 equals that of alpha^t-1 by Frobenius invariance. For the negative case the additional multiplicative factor is (-1)^{d_i}Norm(alpha)^{-t}=(-1)^{d_i(1-t)}c_i^{-t}=c_i^{-t} for odd t. This identity holds also at zero, without division by the numerator. Taking characters gives the result. Singular t are exactly those divisible by at least one o_i.

## Transfer to discriminants

F'_n=G_n=1+X+...+X^{n-1}. Since n=1 mod 4 and leading coefficient is 1/n, D_n=disc(F_n)=n Res(G_n,F_n). The p-integral p^e F_n reduces to H_m(X^{p^e})=H_m(X)^{p^e}; G_n is monic even when p divides n. Hence p^{e(n-1)}D_n/n reduces to Res(G_n,H_m)^{p^e}=(m^{-(n-1)}C(n))^{p^e}. The factor at X=0 is G_n(0)=1; swapping resultants introduces no sign as n-1 is even. The exponent p^e is odd and n-1 even. If n=s^2 with s odd, the rational factors n and p^{e(n-1)} are squares, even when p|s. Thus chi(C(s^2))=-1 certifies nonsquareness of D_n over Q_p. A zero is unknown, not a square certificate.

If u=v^2 mod L with v a unit, and the sign product is -1, multiplication by an odd lift of v permutes odd root residues modulo lcm(2,L) and reverses their nonzero characters. Hence exactly half of the nonsingular odd root classes have a witness, not merely half of the unit classes. The singular fraction is computed by inclusion-exclusion: odd o_i contribute multiples of k_i=prod_{q^a||o_i}q^{ceil(a/2)}, even o_i cannot divide odd squares. This proof is purely algebraic; no equidistribution assumption is required for the exact residue count.

## Three explicit certificates

| p | m | L | u | v | odd-root singular fraction |
|---:|---:|---:|---:|---:|---:|
|11|6|80525|80524|38418|1/16105|
|23|9|154472208|70811929|75786019|1/3218171|
|43|7|21001206|14000761|5009653|1/3500201|

The checker gives the complete factor polynomials, root orders, and signs. In the p=23 case m=9 is itself a square, so uniform inversion cannot reverse the character; the mixed action on the quadratic factor X^2-11X-1 does. For p=43 the factor orders are 6 and 3500201; uniform negative Frobenius is not a square modulo 6, but the mixed action works.

## Simultaneous degree intervals, not merely witness-prime density

On the common odd-root period M=lcm(2,L_11,L_23,L_43)=43538561135984389200 there are independent unit multipliers w_i, each congruent to v_i modulo L_i and 1 modulo the other two periods and modulo 2. Explicit values are 12705528073697574193, 31842840084178307251, 23069397955311853201. CRT compatibility follows directly from the congruences. Each independently reverses one character while preserving the zero pattern. Consequently conditional on any given zero pattern, all sign patterns of the remaining coordinates occur equally often. The three singular divisibility thresholds are pairwise coprime and odd, so the exact fraction of odd residues not certified by any of these three primes is
((1+1/16105)(1+1/3218171)(1+1/3500201))/8.
This is about 0.125008, NOT an upper bound on global counterexamples: it applies only when all three leading bands are active. Singular residues may also have deeper witnesses.

A simultaneous open interval exists with exponents (331,253,211) and dyadic shell 2^1147: the lower endpoint is max(6*11^331,9*23^253,7*43^211,3*2^1146), the upper endpoint is min(7*11^331,10*23^253,8*43^211,7*2^1145). Exact integer comparison proves it nonempty and its square-root interval longer than 2M. Thus the three criteria really can act on the SAME hard-quarter square degrees. Arbitrarily large such proportional intervals follow from recurrence: in log n coordinates the open intersection is an open condition on the torus with periods log 11, log 23, log 43, log 2. Simultaneous Dirichlet approximation gives arbitrarily large positive translations arbitrarily close to zero in all coordinates (if an exact period exists use its multiples). A closed subinterval strictly inside the initial open intersection translates to infinitely many proportionally growing intervals. Integer odd-root counts in them have the stated exact limiting fraction by periodicity. This does not require rational independence of logarithm ratios. The original dyadic hard-quarter interpretation uses #4's candidate formula, but the odd-prime certificates do not.

## Evidence and handoff

Python 3/SymPy 1.14 exact replay: 408 paired checks including singular controls, 19 independent full-degree resultants, 111 joint sign checks. First attempt testing even root residues exposed the odd-exponent hypothesis; corrected before submission. Replay: python3 Yamamura/Research/check_mixed_orbit_symmetry.py. Lean/lake/elan unavailable, cache, project tests and verifier NOT RUN. First formal goal: norm identity under signed Frobenius including zero, then CRT pairing and normalized resultant bridge. Next commands: lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. Target and graph unchanged.

Remaining mathematical obstacle: pointwise existence of a degree-dependent nonresidue (or odd valuation). Even these three independent witnesses have genuine simultaneous residue survivors; repeating this approach with a fixed finite set cannot prove the target (cf. #5/#158). A promising next step is to find a scalable family of mixed-orbit certificates with periods admitting independent CRT actions, then seek a pointwise covering mechanism rather than extrapolating density.
