# Pointwise second-band GRH criterion by a logarithmic tent

Refs #1 (target/exploration), #151/#182/#202/#228, #178/#223/#252/#258, #213/#220/#222/#250. Primary role: mathematical research. Scope comment #issuecomment-7542588436. No target, graph or route changes. Candidate prose proof, not kernel verified. Unlike #228 this is a pointwise sufficient condition, not an exception-count bound. Unlike #182, the conductor condition loses no log n.

## 1. Statement

Let n=s^2>9 be odd, C=(2^n+1)/3, d=sf(C), and D=4d. Then C=3 mod 8, hence d=3 mod 8, d>1 and D is the positive fundamental discriminant. Let chi be its primitive even real Dirichlet character. Assume RH for zeta and GRH for L(s,chi); #258 reports relevant vendored results but we do not claim integration.

Use natural logs and define
    x=n/2, h=log(3/2)/2, c=1/sqrt(6),
    J=8(cosh(h/2)-1), I=sqrt(c)*J, M=sqrt(3)*h,
    B=h*(1+h+log(3)),
    S*(n)=sum_{r|n} min(r log 3, x log x/(2r)).
Numerically I=0.0262833675345 and I/h=0.129645520707.

**Pointwise sufficient inequality for an odd-exponent band-two witness:**
    n I > sqrt(n)*(h log D + 2B + 2J) + 2M*(S*(n)+log 6).       (1)
Then some prime p>3 and odd e>=1 with n/3<p^e<n/2 have (3(2^n+1)/p)=-1. For e=1 alone it suffices to add 2M*(log 4)*sqrt(n/2) to the right of (1). All strict endpoint exclusions are automatic from the weight used below. These claims hold regardless of the dyadic quarter. For odd squares the normalized resultant bridge of #151/#228 applies also if p|s: the rational scalar n/(p^e)^(n-1) and the factor 2^(-(n-1)) are squares.

In particular, under RH/GRH, for every fixed 0<k<I/h all sufficiently large odd squares with log D<=k sqrt(n) have an actual e=1 witness. Explicit conservative version: n>=10^14 and log D<=sqrt(n)/10 suffice. Equivalently, every sufficiently large square degree with no e=1 witness has log D >= (I/h-o(1))*sqrt(n). This does not prove that the actual conductors lie in that range, and is not a claim of finite exceptional set.

## 2. Weil formula and the shifted test

Write g(u)=max(h-|u|,0) and H(t)=integral_R g(u) exp(i t u) du = 2(1-cos(ht))/t^2, with H(0)=h^2. H is entire, real nonnegative on R, and O_h((1+|Re t|)^(-2)) in each fixed horizontal strip. Thus the standard Guinand-Weil formula applies, with all zero sums absolutely convergent. Reference: Iwaniec–Kowalski, Analytic Number Theory, Theorem 5.12 (general explicit formula); see also Zhao, Conditional estimates on the argument of Dirichlet L-functions with applications to low-lying zeros, Lemma 4, https://doi.org/10.1112/blms.70360, formula (13), for the Dirichlet normalization. Use Fourier transform H(t)=int g(u)e^(itu)du, inverse with 1/(2pi). For any real even test g0 with a transform H0 of these regularity properties, for a primitive nonprincipal even character of conductor D:
    sum_rho H0((rho-1/2)/i)
      = g0(0) log(D/pi) + A(g0)
        - 2 sum_{m>=2} Lambda(m) chi(m) g0(log m)/sqrt(m),
    A(g0)=(1/(2pi))*int_R H0(t) Re Gamma'/Gamma(1/4+it/2) dt.
For zeta use D=1, chi(m)=1, and add H0(i/2)+H0(-i/2) for its poles. This is the same gamma factor for both even completed functions. No restriction D<=n occurs in this identity.

For L=log(cn), let g_L(u)=g(u-L)+g(u+L), H_L(t)=2cos(Lt)H(t). Since n>3, L>h; g_L(0)=0. The support on positive u is exactly [log(n/3),log(n/2)] with zero endpoints. Set w(t)=t^(-1/2)g(log(t/c)), and
    T_chi = sum_{m>=2} Lambda(m) chi(m) w(m/n),
    T_zeta = sum_{m>=2} Lambda(m) w(m/n).
Here 0<=w<=M and its support is [1/3,1/2]. Under GRH, write rho=1/2+i gamma and A_chi(L)=sum_gamma H(gamma)cos(L gamma), likewise A_zeta(L). Subtracting the two shifted explicit formulas cancels the gamma integrals *exactly* (and g_L(0)=0 removes the conductor term). The pole contributions give the exact identity
    (T_zeta-T_chi)/sqrt(n)
       = 2cosh(L/2) J - A_zeta(L) + A_chi(L).                 (2)
Since H(i/2)=J, the first term after multiplying by sqrt(n) is n I + J/sqrt(c). No unspecified errors or prime powers discarded in (2).

## 3. Explicit zero mass without a log n loss

Let Z_chi=sum_gamma H(gamma), Z_zeta likewise. The unshifted test has h<log 2, so *every* prime and prime-power term vanishes in its Weil formula. Thus
    Z_chi=h log(D/pi)+A(g),
    Z_zeta=-h log(pi)+A(g)+2J.
By GRH, H(gamma)>=0, so |A_chi(L)|<=Z_chi and |A_zeta(L)|<=Z_zeta.

For completeness the archimedean term is controlled uniformly with no unspecified constant. From
    psi(z)=-EulerGamma+integral_0^infty (e^-v-e^(-z v))/(1-e^-v) dv
and Fourier inversion:
    A(g)=-EulerGamma*h
          +integral_0^infty [h e^-v-e^(-v/4)g(v/2)]/(1-e^-v) dv.
Justification: truncate the v integral first; H is integrable. Near v=0 the cosine difference has H-weighted integral proportional to h-g(v/2)=O(v), because H>=0; the other exponential difference is O(v). At infinity exponential convergence applies. Hence the interchange is justified. For 0<v<=2h the numerator is <=v/2, denominator >=v/(1+v); integral there <=h+h^2. For v>=2h the integral is -h log(1-e^(-2h))=h log 3. Dropping -EulerGamma*h gives A(g)<=B. Dropping the negative log(pi) terms yields
    Z_chi+Z_zeta <= h log D + 2B + 2J.
Insert in (2) to get the explicit lower bound
    T_zeta-T_chi >= n I - sqrt(n)*(h log D+2B+2J).            (3)
The key is using compact log support and a nonnegative zero transform; summing absolute values of unsmoothed 1/rho terms would cost log n. This does not remove log D itself.

## 4. Singular primes and prime powers

For p>3 dividing C, ord_p(2)=2r for some odd r|n, and p=1 mod 2r. At fixed r all such primes divide 2^r+1, hence their total log weight up to x is <=r log 3; counting progression slots gives <=x log x/(2r). Sum over r|n to obtain S*(n), including p|n. This bound applies to *all* singular primes p<=x, not just exponent one. It is valid even when v_p(C)>0 is even, so chi(p) need not vanish.

Each prime has at most one power in (n/3,n/2) since their ratio is at least 2. If no odd-exponent witness exists, then each contributing p^e with p>3 and p not dividing C has chi(p)^e=1: for even e automatic, for odd e by absence of witnesses. The remaining terms are nonnegative, each at most 2M log p, and p=2,3 together cost at most 2M log 6. Consequently
    T_zeta-T_chi <= 2M(S*(n)+log 6).
If only e=1 witnesses are excluded, also allow arbitrary signs at e>=2, whose distinct primes satisfy p<=sqrt(x) and total log weight <=theta(sqrt(x))<=log(4)*sqrt(x) by the classical elementary Chebyshev bound. This proves both versions of (1) via (3).

The singular bound obeys S*(n)<=tau(n)*sqrt(x log x log 3/2)=o(n) since tau(n)=n^o(1). Thus the asymptotic constant I/h follows. For a fully explicit sufficient cutoff for the conditional small-conductor case, use the stronger elementary bound tau(s^2)<3 n^(1/4) for odd s. Indeed for every odd prime p and a>=1, the ratio (2a+1)/p^(a/2) decreases for a>=1; for p>=11 its maximum <=1, and the exceptional p=3,5,7 yield product 27/sqrt(105)<3. Thus S*<=1.5 n^(3/4)*sqrt(log n log 3).

For n>=10^14, log D<=0.1 sqrt(n), use h>0.20, h<0.21, sqrt(c)>0.63, J>=h^2, M<0.37, B<0.486, J<0.05. These elementary inequalities follow from logarithm and exponential bounds (e.g. their convergent Taylor series). Then I-0.1h>0.026h>0.0052. The term 3M n^(-1/4)*sqrt(log n log 3) decreases for n>=10^14 and is <3*0.37*0.000317*6<0.00212 there. The normalized other errors in (1), including the exponent>=2 term, are <0.000001. Hence strict (1), even for exponent one. #222's reported arithmetic coverage through n=10000000200000001 would overlap this cutoff for a *combined* proof if the conductor bound were established for all sufficiently large hard-quarter degrees; #250 provides smaller kernel-checked coverage. Neither proves the missing conductor hypothesis.

## 5. What remains for genuinely large conductors

Equation (2) provides a pointwise one-sided spectral target rather than an averaged exception count. In the absence of an odd-exponent witness it implies
    A_chi(log(cn)) <= -I sqrt(n) + Z_zeta
                       + 2M*(S*(n)+log 6)/sqrt(n)
                    = -(I-o(1))*sqrt(n).
For exponent one add the same Chebyshev term. Thus a uniform lower bound A_chi(log(cn))>=-(I-epsilon)*sqrt(n) for the *actual* characters would suffice asymptotically, even if log D~n. Ordinary GRH only locates the zeros and yields the absolute mass O(log D), not this oscillatory cancellation. This is an explicit restatement of the remaining analytic obstacle using the zero spectrum, not a proof of cancellation. The small-conductor criterion improves #182 by an unbounded log factor but does not reach log D of order n. #182 also correctly notes that log D~n is not established unconditionally; abc predicts it.

A generic-conductor-only argument with the bound log D<=n log 2+O(1) cannot work. Indeed let P be the product of distinct odd primes with some power in the second band. CRT gives 1<=a<=8P with a=3 mod 8 and a=1 mod P. Its squarefree kernel d0 is 3 mod 8, >1, coprime to P and (d0/p)=+1 for every p|P. The primitive even real character of conductor 4d0 therefore has no negative signs at ANY odd-prime second-band power, despite log(4d0)<=log(32P). By PNT,
    log P <= theta(n/2)-theta(n/3)+theta(sqrt(n/2))
           = n/6+o(n).
This does not construct a counterexample for d=sf(C); d0 need not come from an exponential or cyclotomic value. It demonstrates that size and mod-8 information alone cannot bridge the remaining scale, even under GRH. Exact exponent/period structure of C is essential.

The all-hard-quarter strict e=1 claim without finite exceptions is false at n=25: n is in [24,28), p=11 is the only prime in (25/3,25/2), and 2^25=-1 mod 11. #245 records an actual odd local valuation at p=11; this is not a counterexample to Yamamura or to the remaining-large-degree witness claim. Prime p=3 at e=2 is not a negative unit witness.

## Verification and handoff

Replay:
    python3 Yamamura/Research/check_smoothed_band_two.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Local Python 3.13.5 replay: 60 hard-quarter roots in 3<=s<=501; 86,355 eligible p>3 prime-power pairs, 23 singular pairs, one root (s=5) without e=1 or odd-exponent negative witness; checked singular order and total weight bound. Numerical threshold margin at 10^14 was 0.004027504440; at 10^16 0.005339908961 and 10^20 0.005935182871. Runtime 0.93s, peak RSS 96704 KiB. Initial local control erroneously listed 2^3 in band two at n=25; corrected to (3,2),(11,1), and final run passed. Numeric constants are controls; the analytic proof is in sections 2–4. This is not new total finite coverage or a numerical verification of GRH/Weil. Lean 4.36.0 now contains `Yamamura.Research.SmoothedBandTwoPointwiseGRH`: kernel-reduced exact factorization of the small exceptional `n=25` seed conductor, square cutoff arithmetic, conservative/asymptotic constant integer comparison, finite-control counts, and replay dimensions. The logarithmic-tent transform, primitive even-character explicit formula, singular-order correction, partial summation, odd-exponent variant, CRT obstruction, and #151 transfer remain unformalized. Local verification: PASS exact Python checker (60 hard-quarter roots, 86,355 eligible pairs, 23 singular pairs, one small miss); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). No changes to formal graph or target. First formal obligation: log-tent transform and explicit formula with an even primitive character and zeta, then singular order and #151 normalized resultant transfer. First mathematical obligation: uniform one-sided oscillatory zero cancellation for actual exponential seeds (or a separate pointwise witness mechanism) in the large-conductor range. Do not mark formal/linked before verification.
