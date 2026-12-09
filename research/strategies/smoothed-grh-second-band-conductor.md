# A smoothed pointwise GRH second-band criterion and a multiband conductor obstruction

**Concurrent review (through PR #276):** #273 and especially #274 independently obtained the logarithmic-tent improvement; #274 has the same limiting constant and also gives a generic CRT countermodel and odd-exponent variant. #265 gives a stronger generic countermodel with prime-factor congruence constraints and an order-compression obstruction. Credit those PRs; sections 1–3 are an independent derivation, with the explicit strengthened cutoff/constant pair below, and section 5 strengthens the basic CRT example in a different direction (a linear lower bound on log q and splitting at every odd prime <=n/2, without the extra factor constraints of #265). The distinct analytic delta is section 4: a uniform lower bound on the absolute spectral mass for arbitrary nonnegative smooth weights jointly supported over ALL second-band prime-power windows. No novelty claim for the shared logarithmic-loss removal or the basic conductor-only counterexample. Credit #245 for the known n=25 singular witness.

Refs #1 (target, exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7542647657), #68, #151, #178, #182, #202, #209, #213, #220, #222, #223, #228, #241, #246, #250, #252, #258. Primary role: mathematical research. Prose proof candidate, not a kernel-checked theorem. Target, Result, graph, route and verifier unchanged.

## Exact new claims

1. Let n=s² with s odd, n>=10^14, C=(2^n+1)/3, d=sf(C), q=4d. Assume RH for zeta and GRH for the primitive real quadratic Dirichlet character of conductor q. If log q <= (3/25)sqrt(n), there is a nonsingular second-band prime n/3<p<n/2 with (3(2^n+1)/p)=-1. This is a pointwise criterion, not an average. Asymptotically the permissible constant is any c below
   A=8(cosh(h/2)-1)/(h*6^(1/4))=0.1296455...,
   h=log(3/2)/2, with log q <= c sqrt(n). For this asymptotic claim ordinary PNT suffices in place of RH for zeta. This removes the logarithmic loss in #182's sufficient conductor range; it does not establish that actual seed conductors obey the improved bound.
2. For a primitive real even character of conductor q>1 satisfying GRH, any nonzero nonnegative smooth weight supported on the union of all admissible second-band prime-power windows with base at least 5 has an absolute zero-sum lower bound (section 4). If log q is of order n, even taking all such windows together and smoothing cannot make the absolute zero-sum error smaller than the integral main term. This is a limitation of the triangle-inequality method, not a lower bound on the actual signed zero sum.
3. Unconditionally, for every sufficiently large integer n there exists a positive squarefree d'=3 mod 8 with log(4d') between (1/6-o(1))n and (2/3+o(1))n such that (d'/p)=+1 at EVERY odd prime p<=n/2. In particular a generic theorem using only parity, nonsquareness, the seed's exponential conductor upper bound and GRH cannot force a negative sign in any second-band prime-power window. The countermodel does not assert d'=sf(C).

## 1. The actual local bridge and singular correction

For odd n>=3, C=3 mod 8, hence d=3 mod 8, q=4d>1, and the primitive real even character chi of Q(sqrt(d)) has chi(p)=(d/p) at odd primes. If p>=5, p not dividing C, this is (3(2^n+1)/p). By #151/#228, for n=s² and 2p^e<=n<3p^e a negative nonsingular character implies actual rational discriminant nonsquareness. The ramified extension of this bridge is already explained in #228. We use e=1 for the positive theorem.

For x=n/2, y=n/3, singular primes p in (y,x) divide C. Let ord_p(2)=2r; then r|n and p divides 2^r+1. At fixed r their total log weight is at most r log 3 and also x log x/(2r) by p=1 mod 2r. As in #182,
    S <= S_*(n) := sum_(r|n) min(r log 3, x log x/(2r))
      <= tau(n) sqrt(x log x log 3/2).
This includes even-valuation singular primes (which may be unramified for chi). No singular prime is treated as a valid negative-unit witness.

For an odd square n, tau(n) <= (27/sqrt(105)) n^(1/4) < 3 n^(1/4). To see this, write each exponent as 2a. For p>=11, (2a+1)<=3^a<=p^(a/2). For p=3,5,7 the maximum of (2a+1)/p^(a/2) occurs at a=1: the ratio of successive terms for a>=1 is at most (5/3)/sqrt(p)<1. Including a=0 gives the claimed product.

## 2. A triangular log weight removes the log n conductor loss

Use the standard Guinand-Weil explicit formula for a primitive nonprincipal Dirichlet character. Conventions: H_f(s)=integral_0^infty f(t)t^(s-1)dt, f^sharp(t)=t^(-1)f(1/t), F(u)=exp(u/2)f(exp u). For a real even character of conductor q>1 and an admissible real weight f, the formula is

    sum_rho H_f(rho) = log(q/pi) f(1) + G(f)
       - sum_(m>=2) Lambda(m) chi(m) (f(m)+f^sharp(m)),
    G(f) = (1/(2pi)) integral_R H_f(1/2+iv) Re psi_Gamma(1/4+iv/2) dv.

Equivalently
    G(f) = -gamma_E f(1)
      + integral_0^infty [2 exp(-2u) f(1) - f(exp u) - f^sharp(exp u)]
                         /(1-exp(-2u)) du.

Here psi_Gamma is Gamma'/Gamma and gamma_E is Euler's constant. Zeros are counted with multiplicity. See Iwaniec-Kowalski, Analytic Number Theory, section 5.5, and the explicitly normalized formula (2.1)-(2.5) at https://openmaths.org/courses/NT-EXPF/NT-EXPF-02.html . For our continuous piecewise linear log weights, Fourier decay is O((1+|v|)^(-2)) on fixed strips and the sum is absolutely convergent (standard zero-counting bound); all integrals converge. Alternatively smooth the corners and take the limit. These statements apply to primitive characters; no imprimitive Euler factors are lost because singular primes are accounted for separately.

Set h=log(3/2)/2, u0=log(n/sqrt(6)), T(u)=max(0,1-|u|/h), and
    w(t)=t^(-1/2) T(log t-u0).
The support is [y,x], with zero endpoint weights. For real v,
    H_w(1/2+iv)=exp(iv u0) J(v),
    J(v)=2(1-cos(hv))/(h v²) >=0, J(0)=h.
This follows by integration or convolution of two intervals.

Apply the formula first to the centered weight f0(t)=t^(-1/2)T(log t). Then f0(1)=1, f0^sharp=f0, and its support is [exp(-h),exp(h)] with exp(h)<2. No prime-power term occurs. On GRH, H_f0(rho)=J(Im rho)>=0, so exactly
    sum_rho |H_w(rho)| = sum_rho J(Im rho)
       = log(q/pi)+G(f0).
This equality, rather than a term-by-term crude zero-count estimate, is the key improvement. To bound G(f0), for 0<u<h its integrand numerator is
    2 exp(-2u)-2 exp(-u/2)(1-u/h) <= 2u/h.
Use 1-exp(-2u)>=2u exp(-2u), hence the integral over (0,h) is at most exp(2h)=3/2. The tail over (h,infty) is exactly -log(1-exp(-2h))=log 3. Dropping -gamma_E and -log pi gives
    sum_rho |H_w(rho)| <= log q + 3/2 + log 3 < log q+3.

Now w is supported strictly above 1 for n>=300, with w(1)=0 and w^sharp(m)=0 at m>=2. Its archimedean term is nonpositive by the integral formula, because w>=0. Thus
    sum_m Lambda(m)chi(m)w(m) <= log q + 3/2 + log 3.
This is a signed prime-power sum bound with no log n multiplier on log q.

The integral main term is
    M=integral_y^x w(t)dt
     = sqrt(n)/6^(1/4) * (8/h)(cosh(h/2)-1)
     >= h sqrt(n)/6^(1/4) > sqrt(n)/8.
For the last inequality use h>1/5 and 6^(1/4)<8/5.

## 3. Effective cutoff and comparison with finite work

Assume RH for zeta and use Schoenfeld's Theorem 10 (1976, Math. Comp. 30, 337-360, DOI https://doi.org/10.2307/2005976): |psi(t)-t|<=sqrt(t)log²(t)/(8pi) for t>=73.2. We only apply it at t>=y>=100. Stieltjes integration by parts (w vanishes at endpoints) and the identity
    integral_y^x sqrt(t)|w'(t)| dt
       = integral_-h^h |T'(u)-T(u)/2| du <= 2+h/2
give
    sum_m Lambda(m)w(m) >= M-E,
    E=(2+h/2)log²(x)/(8pi).
There is no use of a short-interval asymptotic uniform in q.

Bound the total log weight of prime powers of exponent >=2 up to x by the entirely elementary
    P_*=(sqrt(x)+log_2(x)*x^(1/3))*log x.
Indeed count integer bases <=sqrt(x) for exponent 2 and <=x^(1/3) for every larger exponent up to log_2(x), and bound each log base by log x. Since w<=1/sqrt(y), if no actual nonsingular negative witness exists, chi(p)=+1 at every nonsingular prime with positive w. The loss relative to the untwisted weighted sum is at most twice the weight of singular primes and higher prime powers. Therefore the following explicit finite inequality is sufficient:
    M-E-2(S_*(n)+P_*)/sqrt(y) > log q + 3/2 + log 3.       (1)

For n>=10^14, the sum of E, 2(S_*+P_*)/sqrt(y), and 3/2+log 3 is <0.009 sqrt(n), by the following conservative bounds. Put L=log n. Divide by sqrt(n). The four respective upper bounds are
    3 L²/(8pi sqrt(n));
    5.28 sqrt(3 L log(3)/4)/n^(1/4);
    4 [ L/sqrt(n)+L²/(log(2)*n^(2/3)) ];
    3/sqrt(n).
Here 27/sqrt(105)<2.64 is used rather than 3. Each expression is decreasing for L>=log(10^14)>32 (differentiate the log-power times exponential-decay factors). At n=10^14 use L<33, log 3<1.1, log 2>0.69, pi>3, n^(1/4)>3162, n^(2/3)>10^9. The four bounds are respectively <0.000014, <0.0088, <0.000020, <0.000001; their sum is <0.009. Also h=atanh(1/5)>1/5+(1/5)^3/3 and 6^(1/4)<1.57 imply M>0.129 sqrt(n). Thus (1) follows from log q<=0.12 sqrt(n), since 0.129-0.009=0.12 and the comparisons are strict. This proves claim 1 at the same cutoff 10^14 as concurrent #274, with a 20% larger explicit allowed constant (0.12 vs 0.10). For the asymptotic statement, partial summation with ordinary PNT gives E=o(sqrt(n)), and the other errors are also o(sqrt(n)). Keep the exact main coefficient A above.

This is stronger asymptotically than #182's sufficient log q <= c sqrt(n)/log n (c<0.815284). It does not improve the finite witness range by search. The cutoff 10^14 lies inside #222's reported computational range (s<=100000001, e=2 for s>=291); #250 reports a kernel-checked small-root range through 6001. Those are separate open PRs; the former is not kernel-checked. If the new conductor hypothesis were proved for every residual degree beyond 10^14, the existing ranges would be sufficient after integration/verification. At present no such hypothesis is proved; #182 explains that abc instead predicts log q=(log 2+o(1))n. We do not assert that asymptotic unconditionally.

## 4. Absolute-zero-sum obstruction even with all prime-power windows

For any n>=15, let E0=floor(log(n/2)/log 5), and define U as the union over 1<=e<=E0 of [(n/3)^(1/e),(n/2)^(1/e)] intersected with [5,n/2]. This includes all p>=5 in any second-band exponent. The log-support measure is at most
    L0=log(3/2) (1+log E0)
by the harmonic-sum bound. Let w be any nonzero nonnegative C-infinity compactly supported weight with support in U; write g(u)=exp(u/2)w(exp u), F(v)=integral g(u)exp(ivu)du, and M=integral w(t)dt. Let k(a)=integral g(u)g(u+a)du be its even autocorrelation. It is smooth, compactly supported, k(0)=||g||_2², |k(a)|<=||g||_2², and its Fourier transform is |F(v)|². Applying the explicit formula to f(t)=t^(-1/2)k(log t) gives on GRH
    sum_rho |F(Im rho)|² =
       log(q/pi)||g||_2²
       +(1/(2pi)) integral_R |F(v)|² Re psi_Gamma(1/4+iv/2)dv
       -2 sum_m Lambda(m)chi(m) k(log m)/sqrt(m).
The prime-power sum is supported at m<=n, since log-support differences have size at most log(n/10). The digamma series gives Re psi_Gamma(1/4+it)>=psi_Gamma(1/4)>-5 (the latter equals -gamma_E-pi/2-3log 2). By Plancherel, log pi<2, and sum_(2<=m<=n) Lambda(m)/sqrt(m)<=2 sqrt(n)log n, we get
    sum_rho |F(Im rho)|² >= B ||g||_2²,
    B=log q-7-4 sqrt(n)log n.
All terms are absolutely convergent by smoothness; no uniform derivative estimates are needed. When B>0, use |F|<=||g||_1, ||g||_1<=sqrt(L0)||g||_2, and
    M=integral g(u)exp(u/2)du <= sqrt(n/2)||g||_2
to derive the pointwise obstruction
    sum_rho |H_w(rho)| >= B M / sqrt((n/2)L0).              (2)
For log q>=c n with fixed c>0, the ratio of the absolute sum to M tends to infinity, at least of order sqrt(n/loglog n). Thus nonnegative smoothing or combining any of these windows cannot obtain an o(M) error by bounding the zero sum by its absolute mass. This is not a claim that the actual signed zero sum is large; cancellation among its terms could be decisive. It also says nothing about distinct higher-band characters, where the test is not for one Dirichlet character.

## 5. Unconditional generic character countermodel

Let P be the product of the odd primes <=n/2, omega their number, K=floor(P^(1/3)), and take the unique k0 in {1,...,8} with k0 P=2 mod 8. For j=0,...,K-1 set A_j=1+P(k0+8j). Every A_j is 3 mod 8 and 1 modulo each p|P. Write A_j=d_j t_j² with d_j positive squarefree. Then t_j is odd, d_j=3 mod 8, and every (d_j/p)=+1 for p|P. In particular d_j>1, q_j=4d_j is a fundamental discriminant and the character is primitive, real and even, just like the actual seed character.

To ensure an exponentially large conductor, let D=floor(K/2^(omega+1)). For sufficiently large n, sqrt(1+8PK)<P. For each squarefree d<=D that is coprime to P, the congruence d t²=1 mod P admits at most 2^omega residue classes by the CRT and the quadratic root bound in each prime field. Since t_j<P, at most 2^omega positive t can occur for each such d. Consequently at most D*2^omega<=K/2 of the distinct A_j have d_j<=D. Choose one of the others. By the PNT, log P=(1/2+o(1))n, omega=o(n), and
    log D=(1/6+o(1))n, log(4d_j)<=(2/3+o(1))n.
For all sufficiently large n this fits below log(4C)=(log 2+o(1))n and has no negative character at ANY eligible second-band prime, regardless of exponent. The construction even excludes singularities at those primes. It does not purport to be an example with d_j=sf(C); GRH for the whole class of characters, if assumed, still cannot imply the generic conclusion because the construction is unconditional.

This obstruction and (2) identify why stronger constants or generic conductor-only GRH statements cannot by themselves complete the conjecture. A new input must exploit the special integer C=(2^n+1)/3 at the level of an individual n (for example cancellation in its signed zero sum, or a different correlated family of higher-band characters). #228's square-multiplier averaging controls how many n can fail, but neither its result nor the present conditional criterion makes the exceptional set finite. No universal claim is made.

## 6. Reproducibility and handoff

Known small exception (already implicit in #68/#182): hard-quarter n=25 has only p=11 in the open first-exponent second band and the character is zero. No p>=5 with e>=2 is eligible. This does not refute the conjecture: in fact p=11 is a singular odd-valuation witness. Direct rational arithmetic gives 11 F_25(-2)=55 mod 121. Since G_25=F_25' has a simple root -2 mod 11, Hensel lift it; the value of 11F_25 there agrees mod 121, and all other factors of the resultant are units (the reduced 11F_25 has nonzero-root support only -2). Thus the resultant has 11-valuation one, and its external discriminant factors are squares. See also #242/#248 for singular bridges. This is a check, not claimed as new coverage.

Local exact check: Python fractions.Fraction for 11F_25(-2) modulo 121; Python/SymPy trial of all second-band primes for hard-quarter odd roots below 100. No extrapolation from that scope, no new finite coverage. Numerical evaluation of constants is only a check; the explicit inequalities in section 3 use rational bounds. Lean 4.36.0 now contains `Yamamura.Research.SmoothedGRHSecondBandConductor`: kernel-reduced exact factorization of the `n=25` seed conductor, hard-quarter scale, cutoff/constant integer comparisons, divisor-bound integer comparison, and small-root count. The triangular Fourier identity, primitive-character explicit formula, singular correction, divisor estimate, partial summation, Weil autocorrelation lower bound, and CRT counting argument remain unformalized. Local verification: PASS exact local arithmetic checks described above; PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). No graph promotion.

First formal goals: triangular log-weight Fourier identity and the primitive-character explicit formula with the displayed normalizations, then Schoenfeld partial summation and divisor bound; separate CRT countermodel is elementary. Remaining mathematical goal: establish a pointwise special-seed cancellation estimate or an admissible complementary-band witness without a small-conductor hypothesis. Next commands in a Lean environment:
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py
No changes to fixed Target, Result, proof graph or active route.
