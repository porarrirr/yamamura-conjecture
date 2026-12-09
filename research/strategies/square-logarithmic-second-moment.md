# A second-moment bound for exceptional odd square degrees

Role: mathematical research (exploration). Refs #1 (graph node target), #2 (Frobenius compression), #16/#19 (density over all degrees), #23 (finite-prime obstruction), #25 (finite square sweep). This is a prose proof candidate; the algebraic quadratic geometric resultant is Lean verified, while character pairing and density arguments are not a solution of the target.

## Exact claim

Write \(D_n=\operatorname{disc}(F_n)\) and let \(E=\{s\ge3:s\text{ odd}, D_{s^2}\text{ is a rational square}\}\). Define relative logarithmic upper density in the **square-root parameter**
\[
\overline\delta_{\log}(E)=\limsup_{X\to\infty}\frac{\sum_{s\le X,\ s\in E}1/s}{\sum_{s\le X,\ s\text{ odd}}1/s}.
\]
This is not ordinary natural density and is not a sum of \(1/s^2\).

For every finite set \(\mathcal P\) of primes \(p=2r+1\) with \(r\equiv1\pmod4\) prime, put
\[
\mu=\sum_{p\in\mathcal P}\frac{\log(3/2)}{\log p}\frac{r-1}{2r}.
\]
Then
\[
\overline\delta_{\log}(E)\le\frac1{1+\mu}.
\]
Taking all such \(p\le10^9\) and the exact sieve below gives
\[
\overline\delta_{\log}(E)\le5250/43468348<0.000121.
\]
Using the published alternating-group containment and irreducibility (Cullinan--Gajek-Leonard, INTEGERS 25 (2025), A39, https://arxiv.org/abs/2401.14138), the same bound holds for possible failures of the fixed Galois-group statement on odd square degrees. The bound on discriminants alone does not require that literature.

## Algebraic proof

Let \(n=s^2\) for odd \(s\ge3\), \(G_n=\sum_{j=0}^{n-1}X^j=F'_n\), and suppose \(2q\le n<3q\) with \(q=p^e,e\ge1,p\ge11\). Since \(n\equiv1\bmod4\), the discriminant formula is
\[
D_n=n q^{-(n-1)}R,\qquad R=\operatorname{Res}(G_n,qF_n).
\]
Indeed the leading coefficient of \(F_n\) is \(1/n\); its derivative is monic of degree \(n-1\), and the discriminant sign is positive. The factor \(n q^{-(n-1)}\) is a nonzero rational square. The coefficients of \(qF_n\) are p-integral and reduction gives \(X^q+X^{2q}/2\): precisely \(k=q,2q\) have p-valuation e among \(1\le k\le n\), all other coefficients vanish mod p. Over an algebraic closure of \(\mathbb F_p\), Frobenius to the e-th power permutes the multiset of roots of \(G_n\), even if \(p\mid n\). Thus
\[
R\bmod p=\prod_{G_n(z)=0}z(1+z/2)=2^{-(n-1)}G_n(-2)=\frac{2^n+1}{3\cdot 2^{n-1}}\bmod p,
The algebraic identity `Res(G,X+X²/2)=2^(-(n-1))G(-2)` behind this display is kernel-checked in `Yamamura.Research.QuadraticGeometricResultant`; coefficient reduction and finite-field instantiation remain unformalized.
\]
where products include multiplicity, \(\prod z=1\) by the monic constant term, and \(G_n(-2)=(2^n+1)/3\) for odd \(n\). In particular, a nonzero residue with Legendre symbol \(-1\) certifies that \(D_n\) is not a rational square. A zero residue gives no conclusion.

Now specialize to \(p=2r+1\), \(r\equiv1\bmod4\) prime. Here \(p\equiv3\bmod8\), \((2/p)=-1\), and \(2\) has order \(2r\) (it cannot have order 2 for p>3, and its order does not divide r). On odd square-root residue classes \(s\bmod 2r\), define
\[
C_p(s)=\left(\frac{(2^{s^2}+1)/3}{p}\right)
\]
interpreting division in \(\mathbb F_p\). This is periodic mod \(2r\) and depends only on \(s\bmod r\) among odd integers. Since \(r\equiv1\bmod4\), pick \(i^2=-1\bmod r\) and define the permutation \(s\mapsto t\) of odd classes mod \(2r\) by \(t=is\bmod r,\ t=1\bmod2\). Then \(t^2=-s^2\bmod 2r\) and
\[
C_p(t)=\left(\frac{2^{-s^2}(2^{s^2}+1)/3}{p}\right)=-C_p(s)
\]
because \(s\) is odd. The sole zero among the r odd classes is \(s=0\bmod r\): the equality \(2^{s^2}=-1\bmod p\) holds exactly when \(s^2=r\bmod 2r\). Consequently precisely \((r-1)/2\) of the r classes give a nonzero negative character. This argument does not use a heuristic about random quadratic characters.

## Logarithmic phase and pairwise independence

For each p let \(I_p(s)\) be 1 if (a) the leading base-p digit of \(s^2\) is 2 and the leading exponent is at least 1, and (b) \(C_p(s)=-1\); let it be 0 otherwise. The exponent requirement removes only finitely many s per fixed p. Condition (a) is equivalent, away from this finite set, to
\[
\left\{\frac{2\log s}{\log p}\right\}\in[\log2/\log p,\log3/\log p).
\]
With logarithmic weights, residue classes modulo any fixed positive integer L are uniformly distributed and independent of these one- or two-phase windows. Here is a justification: for an interval [a,b) with a>=1, the sum of 1/s over a fixed residue class mod L equals (1/L) log(b/a)+O_L(1/a), by summation by parts of the progression counting function. The phase windows in the real variable s split [1,X] into intervals whose endpoints lie in finitely many geometric sequences for a fixed pair p,p'. The sum of reciprocal left endpoints is bounded independently of X, so total error is O_{L,p,p'}(1), negligible after dividing by log X. Normalization over odd classes gives the uniform conditional residue distribution. Under u=log s, logarithmic integration is Lebesgue integration in u. Each single phase is uniform; each pair is uniform on the two-dimensional torus because \(\log p/\log p'\) is irrational for distinct primes (unique factorization). Equivalently each nonconstant two-variable Fourier exponential has mean zero on this continuous linear flow, and the interval indicators have measure-zero boundaries.

For distinct p,p' in the family the odd moduli r,r' are distinct primes. CRT makes the two residue tests independent on odd s; the phase tests have the pairwise independent limiting measures just proved. Therefore the first moment of \(I_p\) is \(\alpha_p=(r-1)\log(3/2)/(2r\log p)\), and the cross moment of \(I_pI_{p'}\) is \(\alpha_p\alpha_{p'}\). No claim of joint independence of three or more reciprocal logarithms is needed.

For fixed finite \(\mathcal P\), let \(W=\sum I_p\), with finite-X probability measure proportional to 1/s over odd s<=X. Then the limiting first moment is \(\mu\), and the limiting second moment is
\[
\mu^2+\sum_p\alpha_p(1-\alpha_p)\le\mu^2+\mu.
\]
At finite X Cauchy--Schwarz gives \(\Pr(W>0)\ge (\mathbb E W)^2/\mathbb E W^2\) when the denominator is positive. Every s in E has W=0, because each positive indicator is a valid nonsquare certificate. Taking limits yields the stated upper density bound (the case \(\mu=0\) is trivial).

## Integer certificate

For \(p\le10^9\) and \(r\ge50\), we have \(\log p<21,\ \log(3/2)>2/5,\ (r-1)/(2r)\ge49/100\). The first logarithmic bound follows from \(e^7>\sum_{k=0}^{11}7^k/k!=2959911103/2851200>1000\); the second from the positive power series \(2\operatorname{arctanh}(1/5)=\log(3/2)\). Thus \(\alpha_p>49/5250\). The exact odd-index Eratosthenes sieve enumerates 887005 pairs, of which 887002 have r>=50, so \(\mu>49(887002)/5250\). The numerical bound uses only integer arithmetic.

Reproducibility (local Python 3.13.5, GCC 14.2.0):
- C++ exact sieve p<=10^8: 114722 pairs (114719 r>=50), last p=99998819, 0.12 s, 7680 KB RSS.
- C++ exact sieve p<=10^9: 887005 pairs (887002 r>=50), last p=999998459, 2.56 s, 62592 KB RSS.
- Independent Python bytearray sieve p<=10^8: 114722 pairs; 6229 odd residue checks for p<=2000, exactly one zero and equal positive/negative counts for every pair checked. 2.30 s, 290944 KB RSS.
- Independent uncompressed polynomial resultant (Euclidean algorithm over F_p): 30 checks, 13 negative, 2 zero, including the ramified n=3025,p=11 control. All matched the formula. 1.95 s, 96004 KB RSS.
- Commands:
  - g++ -O3 -std=c++17 Yamamura/Research/square_log_density.cpp -o /tmp/square_log_density && /tmp/square_log_density 1000000000
  - python3 Yamamura/Research/square_log_density.py 100000000
  - python3 Yamamura/Research/square_log_resultant_check.py

## Remaining obstacle and further route

If the sum of \(1/\log p\) over this safe-prime family diverges (e.g. the relevant Hardy--Littlewood prime-pair asymptotic), the bound would give **zero relative logarithmic density** of E. This divergence is not proved here; mere infinitude would not suffice. Zero logarithmic density would still not exclude every exceptional square degree.

The symmetry extends to p=2r+1 with odd r>1 having all prime factors 1 mod 4: multiplication by a square root of -1 mod r again pairs opposite nonzero characters (the number of zeros may change; if ord(2)=2d with d|r, zeros occur when d|s^2). Fuchs--Hsu--Rickards--Schindler--Stange, *Primes represented by shifted quadratic forms: on primitivity and congruence classes*, Acta Arith. 222 (2026), 371--391, Theorem 1.1 (https://arxiv.org/abs/2504.20289), gives \(\gg X/(\log X)^{3/2}\) primes p primitively represented by \(x^2+y^2+1\). For odd p, primitive representation forces x,y both odd, hence \(r=(p-1)/2=((x+y)/2)^2+((x-y)/2)^2\) odd and primitively represented, so its prime factors are all 1 mod 4. This supplies many candidates without safe-prime conjectures. However distinct composite r may share prime factors, and the CRT pairwise independence step no longer follows. A uniform bound on aggregate residue-test covariance (or a suitably large collection of pairwise coprime r) is the next concrete analytic goal. Do not assume either from the cited prime-counting theorem. The other remaining obstacle is degree-by-degree prime selection, not density.

Lean/lake/elan absent in this environment and git ls-remote failed DNS; standard checks NOT RUN. No graph state, target, or active route changes. First formal obligation: the reciprocal exponent Legendre-character pairing over ZMod p and the exact count of negative classes; then coefficient reduction/Frobenius using the now-formalized resultant, progression weighted sums, two-phase equidistribution, second moment. Next commands: lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py in a Lean 4.36.0 checkout. The prime-count computation and handwritten argument remain candidate evidence, not a kernel-checked theorem.
