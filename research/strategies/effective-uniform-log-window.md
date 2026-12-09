# Uniform quantitative logarithmic-window bound for odd even-power degrees

Refs #1, #2, #23, #36. Role: mathematical research. Graph node target, exploration. Candidate proof; the algebraic quadratic geometric resultant is Lean verified, while mod-p reduction and analytic bounds are not. Independently audit the local reduction in #36 and strengthen its fixed-origin limit to a uniform translated-window estimate with a growing witness set.

## Claim

Fix positive integers c,h with c=1 mod 4. Let E be the odd positive t for which disc(F_(c t^(2h))) is a rational square (including t=1 if applicable). For U>=0 and L sufficiently large define P_(U,L) as the probability on odd integers e^U<=t<e^(U+L), with weights 1/t. Uniformly in U,

    P_(U,L)(E) = O_(c,h)(1/log log log L),   L -> infinity.

In fact this holds for the larger set with no witness of the type below among primes p<=2^floor((log L)^(1/8)). Thus the exceptional set has zero upper Banach logarithmic density (in the explicit translated-window sense above); taking U=0 gives the rate O_(c,h)(1/log log log log T) up to T=e^L. The asymptotic constants are not numerically optimized. All logarithms are natural. This does not assert natural density zero or absence of isolated exceptions.

## 1. Independent local argument

Write n=c t^(2h), G_n=1+X+...+X^(n-1), q=p^e with e>=1 and 2q<=n<3q, p>3. Write n=p^a d with p not dividing d. In Z_(p)[X], A=q F_n; its reduction is (X+X^2/2)^q, since only k=q,2q attain the maximal denominator p-valuation. The published discriminant identity (Cullinan–Gajek-Leonard, INTEGERS 25 (2025), A39, eq. (2), https://math.colgate.edu/~integers/z39/z39.pdf) gives D=n q^(-(n-1)) Res(G_n,A), because n=1 mod 4. Modulo p, G_n=(X-1)^(p^a-1)G_d^(p^a). For H=X+X^2/2, H(1)=3/2 is nonzero and its exponent p^a-1 is divisible by p-1. Resultant multiplicativity, Frobenius, and the even degree d-1 give

    Res(G_n,A) mod p = Res(G_d,H)
                    = 2^(-(d-1)) (1-(-2)^d)/3. The algebraic identity `Res(G,X+X²/2)=2^(-(n-1))G(-2)` is kernel-checked in `Yamamura.Research.QuadraticGeometricResultant`; coefficient reduction and finite-field instantiation are not.

This also covers ramification. If p does not divide c and this residue is nonzero, the valuation of D is a-e(n-1), even, and its normalized unit has quadratic character chi_p(c (1-(-2)^d)/3). If that character is -1 then D cannot be a rational square; zero gives no conclusion.

For each prime r=1 mod 4h, r not dividing c, choose a prime p=p_r=3 mod 4 dividing (2^r+1)/3. The quotient is 3 mod 4 and prime to 3 by LTE, so p>3 exists, and ord_p(-2)=r. In particular p=1 mod r, distinct r yield distinct p, and p<2^r. Discard the finitely many r for which p divides c. Since p=1 mod r, d=c t^(2h) mod r even if p divides t. For t nonzero mod r, replacing t by ut with u^(2h)=-1 mod r inverts b=(-2)^(c t^(2h)). Such u exists by 4h | r-1. The character of -b^(-1) is -1 since b has odd order and p=3 mod 4. The identity 1-b^(-1)=-b^(-1)(1-b) pairs the two signs, and b!=1 for t!=0 mod r. Thus exactly beta_r=(r-1)/(2r) of residue classes modulo r are good. Define I_r(t)=1 when t is in a good class and the second band is active; otherwise zero. Then I_r(t)=1 implies t is not in E.

## 2. Uniform conversion from weighted integers to log time

Let A0=e^U, B0=e^(U+L), L>=32. For a periodic indicator f of integer period M, mean rho, the centered sum on any integer interval has absolute value <=M by deleting full periods. Partial summation and comparison of the harmonic sum with its integral give, for real 1<=A<B,

    |sum_(A<=t<B) f(t)/t - rho log(B/A)| <= 4M/A.

For example the centered part is bounded by 2M/A, and the unweighted integer harmonic sum differs from log(B/A) by at most 2/A. Half-open intervals avoid double counting.

The continuous band indicator at v=log t is the circular interval

    (log c+2h v)/log p mod 1 in [log 2/log p, log 3/log p).

Its geometric intervals in t have successive left endpoints with ratio p^(1/(2h)). For t>=1, c>=1 and p>3, negative e are impossible; e=0 is impossible on the actual odd integer degrees n=1 mod 4 (it would require 2<=n<3). It may be kept in the continuous band integral. For one band or an intersection of two bands, each nonempty component begins at A0 or at a band start for one of its primes. Summing reciprocals of the starts gives <=G_h/A0 with G_h=1+2/(1-5^(-1/(2h))). Hence the total weighted conversion error is <=4M G_h/A0.

The denominator of P_(U,L) differs from L/2 by <=8/A0, and is >=L/4 for L>=32. For a single prime r the periodic indicator is odd t in its good class, of period 2r and mean beta_r/2. For a pair r,s it has period 2rs and mean beta_r beta_s/2 by CRT. If r,s<=R, M<=2R^2. Thus after normalization, both single and pair probabilities differ from beta_r times the single continuous band average or beta_r beta_s times the pair average, respectively, by at most

    eta = 64 G_h R^2 / L,

uniformly in U. Indeed the numerator error is <=4M G_h/A0, the denominator error is <=8/A0, and the relevant mean factor lies in [0,1]; use the lower bound L/4 and A0>=1.

## 3. Quantitative two-frequency rectangle discrepancy (elementary proof)

For different p,q<=2^R, integers |k|,|l|<=H not both zero, set omega=2h(k/log p+l/log q). If k,l have opposite signs, the numerator k log q+l log p is the logarithm of a ratio of two different positive integers <=2^(HR), different by unique factorization. By the mean value theorem its absolute value is >=2^(-HR). If k,l have the same sign or one is zero the bound is immediate from p,q>=5. Consequently

    |omega| >= 2h 2^(-HR)/(R log 2)^2,
    |(1/L) integral_U^(U+L) exp(2 pi i omega v) dv|
        <= R^2 2^(HR)/L.

This bound is independent of the starting phase. No conjecture about three or more reciprocal logarithms is used.

For completeness, an explicit rectangle approximation avoids relying on a quantitative equidistribution theorem. Take integer H>=16 and delta=H^(-1/2). On the circle enlarge or shrink a band interval at each endpoint by delta, capping at the whole circle or empty interval. Convolve each with the normalized box of width 2delta. The resulting functions f_+,f_- satisfy 0<=f_-<=1_I<=f_+<=1 almost everywhere; their means differ from |I| by at most 2delta. For k!=0 their Fourier coefficients satisfy

    |fhat(k)| <= min(1/(pi |k|), 1/(2 pi^2 delta k^2)).

This follows by multiplying the Fourier coefficients of the interval and box; whole/empty cases satisfy the same bounds. In particular the Fourier series is absolutely convergent, its l1 norm is at most K=4+2log H, and its tail |k|>H has norm <=1/sqrt(H). For the product of two such envelopes, the zero Fourier term differs from the rectangle area by at most 4delta. The terms with either frequency index exceeding H have absolute sum <=2K/sqrt(H). The remaining nonzero terms have total coefficient norm <=K^2 and each oscillatory integral obeys the bound above. The upper and lower products enclose the actual rectangle indicator. Therefore the error of the pair band average relative to the product of their lengths is at most

    Delta(R,H,L) = (4+2K)/sqrt(H) + K^2 R^2 2^(HR)/L.

The single band average has error <=2(period)/L <=R/L, since its log-time period is log p/(2h). This gives quantitative pairwise equidistribution uniformly in U, including the dependence on growing R.

## 4. Explicit moment bound and asymptotic rate

Take all retained primes r<=R, set S=sum I_r, alpha_r=beta_r log(3/2)/log p_r, mu=sum alpha_r. Let epsilon1=eta+R/L, epsilon2=eta+Delta. Sections 2-3 yield |E I_r-alpha_r|<=epsilon1 and |E I_r I_s-alpha_r alpha_s|<=epsilon2 for r!=s (E denotes P_(U,L) expectation here). Expanding E(S-mu)^2 and using number of terms <=R, mu<=R, gives

    E(S-mu)^2 <= sum alpha_r(1-alpha_r)
                  +(R+2R^2) epsilon1+R^2 epsilon2
               <= mu+R^2(3epsilon1+epsilon2).

Thus for any R>=2,H>=16 with mu>0, an explicit valid upper bound for the exceptional weight fraction is

    min(1, 1/mu + R^2(3epsilon1+epsilon2)/mu^2).

All quantities in this finite inequality depend only on the chosen primes, h,R,H,L, not U. The inequality applies also to the no-selected-witness set. This is a finite-window certificate even before using a prime asymptotic.

Choose R=floor((log L)^(1/8)), H=R^6 for large L. Then HR<= (log L)^(7/8), K=O(log R), and R^2(3epsilon1+epsilon2)=O_h(log R/R)+o(1)=o(1): the exponential term is L^(-1+o(1)) times a polylogarithmic factor. The lower bound p_r<2^r and beta_r>=2/5 imply alpha_r>=2log(3/2)/(5r log 2). The reciprocal-prime Mertens theorem for the fixed progression 1 mod 4h gives mu >= C_h log log R - O_(c,h)(1) with C_h>0; removing finitely many primes is harmless. Hence the displayed finite bound is O_(c,h)(1/log log R)=O_(c,h)(1/log log log L), uniformly in U. This proves the candidate claim, with no GRH. By the same moment bound, for each fixed K0 the fraction with S<K0 is <=(mu+R^2(3epsilon1+epsilon2))/(mu-K0)^2 when mu>K0. Thus arbitrarily many witnesses are available outside a uniformly vanishing fraction of long log windows.

## 5. Limitations and next steps

The uniform bound rules out a positive fraction of exceptions in any sufficiently long translated log window, but it does not prevent sparse isolated exceptions or establish any bound on the largest exceptional degree. Even a zero upper Banach logarithmic density does not imply an empty set. The rate is very slow; it should not be mistaken for a practical exhaustive-search cutoff. The prime asymptotic is for fixed c,h; no uniformity in those parameters is asserted. The proof's exact new delta over #36 is a quantified discrepancy and uniformity over all starting phases, with a growing finite prime bound, not a repeat of its fixed-origin limit.

A route to every degree still needs a pointwise witness construction or another structural discriminant argument, and singular cases are untouched. First unresolved formal goal: the mod-p coefficient reduction/ramified instantiation of the now-formalized resultant identity; then periodic partial summation, explicit two-frequency separation, box convolution estimates and moment bound. No graph node or link marked formal, no target, route, or verifier changes.

Replay: python3 Yamamura/Research/check_uniform_log_window.py (Python 3.13.5, SymPy 1.14.0). Local preliminary run: 67 complement tables, 3360 exact integer frequency checks, 248 weighted-window comparisons (floating log endpoints, tolerance only for numerical checks), 12 independent full-degree modular resultants, 1.96 s, peak RSS 128644 KiB. These finite tests cannot verify the asymptotic estimate; the latter follows from the displayed mathematical argument.

Lean 4.36.0, standard tests and verify.py NOT RUN: lean and lake absent in the available container. On a Lean-enabled checkout run lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. Draft only.
