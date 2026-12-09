# Compactly supported smoothed GRH criterion for second-band prime powers

Refs #1 (target/exploration), #68/#151/#178/#182/#202/#209/#213/#220/#222/#223/#227/#228/#246/#250/#252/#258/#259. Scope: https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7542568424. Primary role: mathematical research. Prose proof candidate, not Lean-verified. No change to Target, Result, proof graph or route.

## Exact claim

Let n=s²>1 be an odd square, C=(2^n+1)/3, d its squarefree part, D=4d. Since C=3 mod 8, d=3 mod 8 and D is the positive fundamental discriminant of Q(sqrt(d)); in particular d>1. Assume RH for zeta and GRH for the primitive real character chi=(D/·). Equivalently assume GRH for the quadratic Dedekind zeta (its Euler product factors as zeta times L(s,chi)). For any integer e>=1 put

    a=(n/3)^(1/e), b=(n/2)^(1/e), x=sqrt(a b),
    h=(log(3/2))/(2e), A=2/h, sigma=1/2+A,

and assume a>=3. Define the explicit divisor sum

    S_*(n,b)=sum_(r|n) min(r log 3, b log b/(2r)).

If

    x h > sqrt(x)(2 log D + 4 log sigma + 8)
           + 2 + 4 sqrt(b) log b + 4 S_*(n,b),              (1)

then some prime a<p<b has (3(2^n+1)/p)=-1, and hence the actual rational discriminant is nonsquare. The criterion is pointwise, not an exceptional-set bound. In particular for e=1:

* For every fixed c < log(3/2)/(4*6^(1/4)) = 0.06476728..., every sufficiently large odd square n with log D <= c sqrt(n) is resolved under the stated RH/GRH.
* Explicitly, every odd square n>=10^12 with log D <= sqrt(n)/32 is resolved under these assumptions.

This removes the extra log n loss in #182's unsmoothed sufficient conductor condition, with singular primes retained. It does NOT prove the actual conductors satisfy the new hypothesis. Indeed #182 explains why abc predicts log D=(log 2+o(1))n. No pointwise coverage for that exponential conductor regime is claimed.

## 1. Local bridge and singular primes

For p>3 and 2p^e<n<3p^e let q=p^e, G_n=1+X+...+X^(n-1). By reduction in Z_(p)[X], qF_n reduces to (X+X²/2)^q. Multiplicativity of the resultant, G_n(0)=1, G_n(-2)=C, Frobenius in F_p, and even n-1 show

    Res(G_n,qF_n)=2^(-(n-1)) C mod p.

The discriminant equals n q^(-(n-1)) Res(G_n,qF_n); its prefactor is a rational square for odd square n, even if p|s. Thus for p not dividing C, chi(p)=-1 suffices. For p dividing C, a positive even valuation can give chi(p)=-1 even though the original symbol is zero: do not count it as a witness.

As in #182, any p>3 dividing C has ord_p(2)=2r with r|n. All distinct primes with this r divide 2^r+1 <= 3^r and satisfy p=1 mod 2r. Up to b their number is at most b/(2r). Consequently their combined log weight is bounded by S_*(n,b), which is at most tau(n) sqrt(b log b log 3 / 2). This applies for any e, even when p divides n.

## 2. Compactly supported Mellin weight

Define w(t)=t^(-1/2) (1-|log t|/h)_+, where t>0. Its support is [exp(-h),exp(h)] with zero endpoints. The Mellin transform is entire:

    W(z)=integral w(t)t^(z-1) dt
        = 2(cosh(h(z-1/2))-1)/(h(z-1/2)^2),

with removable value h at z=1/2. By integration over log t, W(1)>=h and 0<=w(t)<=exp(h/2)<2.

On the critical line, W(1/2+i gamma) is nonnegative and at most min(h,4/(h gamma²)), with the gamma=0 case interpreted continuously. For A=2/h this implies

    |W(1/2+i gamma)| <= 2h A²/(A²+gamma²).

Thus one can use a zero sum weighted by a resolvent rather than truncating the unsmoothed explicit formula. This is the step eliminating the extra log n.

## 3. Zero sums with explicit conductor dependence

Use the completed primitive L-function
Lambda_chi(z)=(D/pi)^((z+delta)/2) Gamma((z+delta)/2)L(z,chi)
with delta=0 for our even real character. Its order-one Hadamard product and functional equation give, under GRH,

    sum_rho A/(A²+gamma²)
      = Re Lambda_chi'(sigma)/Lambda_chi(sigma)
      = (1/2)log(D/pi)+(1/2)psi((sigma+delta)/2)
        + Re L'(sigma,chi)/L(sigma,chi).

Zeros are counted with multiplicity, including possible central zeros. One justification of the first equality: shift to z-1/2, pair zeros at ±i gamma, factor out the central zero, and use the reflection symmetry to eliminate the linear exponential factor in the paired order-one product. The paired log derivative converges absolutely at sigma. For zeta use xi(z)=z(z-1)pi^(-z/2)Gamma(z/2)zeta(z)/2, adding 1/sigma+1/(sigma-1) to the analogous gamma and Euler terms.

Here sigma>10, because h<=log(3/2)/2<0.21. The digamma bound psi(t)<=log t follows from Jensen applied to a Gamma(t,1) variable. The Euler series satisfies |L'/L(sigma,chi)|<=sum_(m>=2) log(m)m^(-sigma)<1 (bound log m<=m and sum m^(-9)); the zeta Euler log derivative is nonpositive. Also 1/sigma+1/(sigma-1)<1. Therefore

    sum_(rho_chi) |W(rho)| <= 2 log D + 2 log sigma + 4,
    sum_(rho_zeta) |W(rho)| <= 2 log sigma + 4.

Indeed the factor 2h A in multiplying the resolvent sum is exactly 4. No unstated uniform-in-conductor constant is used.

For the standard analytic facts used here (functional equation, trivial zeros, order-one completion and explicit formula), see NIST DLMF https://dlmf.nist.gov/25.15 and the compactly supported explicit formula discussion https://openmaths.org/courses/NT-EXPF/NT-EXPF-02.html ; the standard contour argument is also outlined below. These are classical inputs, not new formal Lean declarations.

## 4. Smoothed explicit formula and singular correction

Write T_chi=sum_(m>=1) Lambda(m)chi(m)w(m/x) and T_zeta for the same sum with character 1. The notation Lambda(m) here is the von Mangoldt function, not the completed L-function. Mellin inversion and the absolutely convergent Euler log derivative on Re z>1 express these as integrals of -L'/L(z) x^z W(z), and -zeta'/zeta respectively. Shift left across the pole at 1 for zeta, the nontrivial zeros (negative residues) and trivial zeros (negative residues). The weight is continuous piecewise smooth with W(z)=O_h,Re(z)((1+|Im z|)^(-2)); the standard zero-avoiding horizontal contours give vanishing horizontal integrals by the usual log-derivative bound O(log²(D(|Im z|+2))). On left lines avoiding the trivial zeros, the functional equation gives logarithmic growth plus the absolutely convergent reflected Euler series; x>exp(h) gives exponential decay as Re z tends to -infinity. Thus

    T_zeta=x W(1)-sum_(rho_zeta) x^rho W(rho)-trivial_zeta,
    T_chi=          -sum_(rho_chi) x^rho W(rho)-trivial_chi.

For either trivial-zero sum its absolute value is <=sum_(j>=0) x^(-j) h exp(h(j+1/2)) <1, since x>=3 and h<=log(3/2)/2. This follows by bounding the Mellin integral by h times the maximal exponential; summing over all nonnegative integers overcounts the actual simple trivial zeros. In particular the even-character zero at 0 is included.

Consequently under RH/GRH,

    T_zeta-T_chi >= xh-sqrt(x)(2 log D+4 log sigma+8)-2.

If there is no nonsingular negative second-band prime, the contribution of every nonsingular prime in (a,b) is zero. Singular primes contribute at most 4S_*(n,b), since 0<=1-chi(p)<=2 and w<2. Higher prime powers contribute at most 4 sqrt(b) log b: only p<=sqrt(b) can occur and the total log p per such prime over exponents is <=log b. Endpoints have zero weight. Comparison proves (1). In particular this is not a proof using chi(p)=-1 at even-valuation singular primes.

## 5. Explicit cutoff for the conditional e=1 criterion

For odd square n the divisor bound tau(n)<=3 n^(1/4) is elementary. For an odd prime p, exponent 2k, the ratio (2k+1)/p^(k/2) has successive ratio (2k+3)/((2k+1)sqrt(p)). Its maximum is 3/sqrt(p) for p=3,5,7 and 1 for p>=11. Hence the product of maxima is 27/sqrt(105)<3.

For e=1, b=n/2 and x=n/sqrt(6), the singular bound gives

    4 S_*(n,b) <= 6 sqrt(log 3) n^(3/4) sqrt(log n)
                 < 7 n^(3/4) sqrt(log n).

Also x>0.4n, sqrt(x)<0.65 sqrt(n), h>0.2, sigma<10.5 and 4 log sigma+8<18. If log D<=sqrt(n)/32, then xh>0.08n and the conductor term 2sqrt(x)log D<0.040625n. The remaining right side of (1), divided by n, is at most

    (12+4 log n)/sqrt(n) + 2/n + 7 sqrt(log n)/n^(1/4).

For n>=10^12 each term is decreasing (differentiate, or use log n>2). At 10^12 the expression is <0.0373, using log(10^12)<28 and sqrt(28)<5.3; this is less than 0.039375. Thus (1) follows. Asymptotically the same proof gives every c<h/(2*6^(1/4)), because all non-conductor errors are o(n).

The finite interval below 10^12 lies within the computational coverage of #68 and #222 (with small exceptions handled separately). In particular n=25 is a hard-quarter square for which the literal e=1 negative-symbol claim is false: the only prime is 11, and 2^25=-1 mod 11. This is not a counterexample to the conjecture: #245 gives a singular odd-valuation witness there. #250 reports kernel-checked finite square coverage only through s=6001; the larger searches must not be described as kernel-checked.

For fixed e>1, (1) similarly gives a sufficient conductor range of order n^(1/(2e))/e, not an improvement over e=1 for the same D. This demonstrates why replacing primes by prime powers in a generic GRH estimate alone does not overcome the large-conductor barrier.

## 6. Limits, replay and handoff

#228's O(sqrt(Y) exp(C sqrt(log Y loglog Y))) candidate count is not a finite-exception result. Its full strategy note was reviewed; it uses averaging over square multipliers, one large private order, a common-cofactor bin, and an arithmetic large sieve. The present theorem is different: a pointwise conditional criterion, not an improvement of that count. It cannot dispose of even one actual remaining degree without the conductor hypothesis or another pointwise argument. The bound log D=O(n) by itself does not imply log D asymptotic to n; #182 correctly distinguishes the abc prediction.

Exact remaining mathematical goal: obtain a uniform cancellation estimate for the actual seed characters in at least one admissible band at each remaining n, or prove another sufficient pointwise witness criterion that works with log D of order n. The present contour estimates do not provide this.

Finite controls: hosted V8 replay of the same arithmetic as the committed JS checker: 249 odd roots 5..501, 1,453 admissible (n,e) bands with 1<=e<=6, 325,167 prime-band pairs, 99 singular pairs; exact modular powers and sieve, floating log-bound checks, tau bound, n=25 control and cutoff arithmetic passed. The reported cutoff remainder ratio is 0.03691817647476225. These are finite controls, not verification of analytic inputs. Lean 4.36.0 now contains `Yamamura.Research.SmoothedGRHSecondBand`: kernel-reduced exact factorization of the small exceptional `n=25` seed conductor, square cutoff arithmetic, conservative/asymptotic constant integer comparison, finite-control counts, and replay dimensions. The compact triangular Mellin inversion, resolvent identity, primitive-character explicit formula, singular correction, partial summation, and finite-band witness transfer remain unformalized. Local verification: PASS exact JS/V8 checker (1,453 bands, 325,167 prime-band pairs, 99 singular pairs plus cutoff controls); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). No formal or linked promotion.

    node Yamamura/Research/check_smoothed_grh_band.js
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

First unresolved formal obligation: compact-support Mellin inversion for the triangular log weight, then the completed log-derivative identity and the smoothed explicit formula, then (1) and the #151/#202 bridge. The analytic theorem is a prose candidate requiring independent mathematical review; the complete target remains open.
