# An unconditional infinite Band-2 bank, and larger witnesses in every Q3 block

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7588033625)),
#48, #57, #61, #576, #577 and #579. No edits to the fixed target, result,
graph, route, toolchain, workflow or verifier.

**Results.**

1. There is an unconditional explicit construction, with no assumption on
   safe primes, of a second-band detector for every prime \(\ell\equiv1\bmod4\).
   The construction and a continuous logarithmic second moment prove
   logarithmic density one of nonsquare discriminants among odd squares
   (including composite roots). Among prime squares, with prime-root weight
   \((\log q)/q\), the fraction with an actual odd-valuation prime
   \(p>n^{1/6}\) tends to one. The same conclusions hold restricted to Q3 and
   in Cesàro mean of Q3 block fractions. This particular proof of density
   one does not give natural density by itself.
2. Combining the *variable-prime* short-window result of #61 with a new
   joint primitive-order budget gives stronger uniform quantitative-scale
   statements for prime squares: in **every** sufficiently large Q3 block,
   a fraction \(1-o(1)\) has an actual odd-valuation prime \(p>n^{1/6}\);
   at least **62%** has one \(p>n^{1/5}\). No alignment at a fixed
   prime is needed. The proportion \(1-o(1)\) at exponent \(1/6\)
   also holds for ordinary prime-root counts in \([Y,cY]\) for fixed \(c>1\).
   In polynomially short windows of length \(H\ge Y^{6/7+\epsilon}\)
   the number of failures is \(o(H/\log Y)\); this is an absolute
   bound, not a short-interval lower bound on prime counts.

These bounds do not exclude isolated exceptional degrees and do not
prove the full conjecture.

## 1. Prime-order angular detectors without safe primes

For prime \(\ell\equiv1\bmod4\) put \(D_\ell=(2^\ell+1)/3\).
Then \(D_\ell\) is odd and \(D_\ell\equiv3\bmod4\). Also \(3\nmid D_\ell\):
\(\ell\equiv1\) or \(5\bmod6\), so \(2^\ell+1\equiv3\) or \(6\bmod9\).
Choose an odd-exponent prime factor \(s_\ell\equiv3\bmod4\) of \(D_\ell\).
These factors are distinct across different \(\ell\), since
\(\operatorname{ord}_{s_\ell}(-2)=\ell\): the order divides \(\ell\), and
order one would force \(s_\ell=3\). In particular
\(\log s_\ell\le\ell\log2\). This construction uses existence of prime
factors, not an algorithm to factor all the integers efficiently.

For an odd square \(n=r^2\) in Band 2 at \(s=s_\ell\), i.e.
\(2s^e\le n<3s^e\), \(e\ge1\), normalize by \(s^e\).
Modulo \(s\), \(s^eF_n(X)=X^{s^e}+\tfrac12 X^{2s^e}\).
Moving the Frobenius over the geometric resultant works even if
\(s\mid n\): resultant with the monic geometric polynomial is a
product over all roots with multiplicity, and Frobenius permutes the
roots with multiplicity because the polynomial is over the prime
field. The monomial factor gives 1 and the leading scalar,
of exponent \(n-1\), is square. Thus the discriminant local
character, whenever the normalized resultant is a unit, is
\[
 \chi_s\bigl(S_n(a)\bigr),\qquad
 S_n(a)=(a^n-1)/(a-1),\quad a=-2.
\]
Here the square rational prefactor is \(n s^{-e(n-1)}\). The switch
of resultant order has positive sign since \(n-1\) is even.

If \(\ell\nmid r\), the nonzero square class \(z=r^2\bmod\ell\)
has \(u=a^z\ne1\). Replacing \(z\) by \(-z\) pairs it with \(u^{-1}\);
both exponents are square since \(\ell\equiv1\bmod4\). The ratio
of the two geometric values is \(-u^{-1}\), of character \(-1\)
because \(u\) has odd order and \(s\equiv3\bmod4\). Thus exactly
half of the nonzero root classes modulo \(\ell\) are negative
(among all roots the fraction is \((\ell-1)/(2\ell)\)). For every
such row the resultant is a unit and the full rational discriminant
is nonsquare. The pairing proves the exact sign count, not a Weil
or random-sign heuristic.

## 2. Continuous logarithmic second moment

Fix a finite bank of these detectors first. In the variable
\(u=\log r\), Band 2 at \(s\) is the fixed interval
\([\log_s2,\log_s3)\bmod1\) for \(2u/\log s\); the lower restriction
\(e\ge1\) costs only bounded initial ranges. Its logarithmic
frequency is \(w_s=\log(3/2)/\log s\). For two different primes
\(s,t\), the continuous frequencies \(2/\log s,2/\log t\) have
irrational ratio: a rational ratio of the logs would give equality
of two positive prime powers. The continuous flow is therefore
equidistributed on the two-torus (integrate its nontrivial Fourier
characters). No claim about the discrete sequence at integer
dyadic indices is used.

For odd integer roots use weights \(1/r\); for prime roots use
\((\log r)/r\). On each interval on which these one or two band
indicators are constant, residue proportions are given by the
odd-class count or by the prime number theorem in the fixed
residue moduli, followed by partial summation. To justify summing
errors: there are \(O(\log Y)\) interval boundaries up to \(Y\)
for the fixed primes, and after discarding a fixed initial interval,
the weighted prime progression error on \([v,w]\) is at most
\(\epsilon(1+\log(w/v))\) by partial summation of
\(\vartheta(x;m,a)=x/\varphi(m)+o(x)\). Integer harmonic sums in
fixed residue classes obey the same bound, even \(O(1/v)\).
Then let \(\epsilon\to0\). Consequently the limiting single and
pair probabilities are the continuous phase probabilities
times the corresponding residue probabilities, with the root
conditions independent by CRT since each detector uses a different
prime \(\ell\). In particular the indicator variables are
pairwise independent in this limiting logarithmic measure.

The expected number of hits \(\mu\) in the finite bank is the sum
of \(w_{s_\ell}(\ell-1)/(2\ell)\) for odd roots, or of
\(w_{s_\ell}/2\) for prime roots. The variance is at most \(\mu\).
The sum of these expectations over all \(\ell\) diverges:
\(w_{s_\ell}\ge\log(3/2)/(\ell\log2)\) and the sum of the inverses
of primes \(1\bmod4\) diverges by the PNT in that progression.
Chebyshev gives fraction at most \(1/\mu\) with zero hits, for
each fixed bank in the logarithmic limit. Enlarge the bank only
**after** taking that limit. The exceptional upper logarithmic
density is zero. The odd prime roots have negligible \(1/r\)
weight, so the odd result also holds restricting to composite
roots.

The Q3 root intervals
\([\sqrt{3/2}\,2^{k/2},\sqrt{7/4}\,2^{k/2})\) are disjoint and
carry positive logarithmic density. In each interval the weights
are comparable to \(2^{-k/2}\) (odd roots) or \(k2^{-k/2}\) (prime
roots); the same constants uniformly compare the sum of exceptional
weights to the ordinary exceptional fraction in the block, by PNT
in the prime case. Therefore a zero exceptional upper logarithmic
density implies a zero exceptional Cesàro mean of block fractions.
This step avoids any joint independence involving \(\log 2\)
and logarithms of two detector primes. It does not imply that
every block has small exceptional fraction for a *fixed* bank.

## 3. One budget for all small odd valuations of prime-square degrees

Write \(n=q^2\) with \(q\) prime. In ranges of interest \(p\le n^{1/5}<q\).
The normalized discriminant is a square multiplier times the two
cyclotomic resultants at conductors \(q,q^2\). If \(v_p\) of the
full discriminant is odd, one of these norm factors has odd valuation.
A prime ideal with odd residue degree and positive valuation occurs
in that factor: otherwise each contribution to the norm valuation
is even. Away from \(q\), this degree is
\(d=\mathrm{ord}_{q^j}(p)\) at conductor \(q^j\), \(j=1\) or 2.
The reduction of \(p^e F_n\) is \(H_b(X^{p^e})\), where
\(e=\lfloor\log_p n\rfloor\), \(b=\lfloor n/p^e\rfloor\le p-1\).
A primitive \(q^j\)-th root vanishes in that reduction, so its
irreducible factor divides \(H_b(X)/X\) after Frobenius relabeling.
Consequently \(h=\mathrm{ord}_q(p)\le d\le b-1\) is odd and
\(q\mid\Phi_h(p)\). This works at all depths and in **all** character
sectors; it does not spend the same root budget separately for each
detector.

For \([X,2X]\) and \(p\le n^{1/6}\), split at \(C=(2X)^{1/7}\).
For \(p\le C\) charge every odd order up to \(p-2\); this costs
\(O(C^3\log X)\) even using an integer sum. For \(p>C\), we still
have \(e\ge6\) by the actual cutoff, so \(b\le 2X/p^6\).
The remaining cost in logarithms of primitive values is
\(O(X^2 C^{-11}\log X)\). Thus the product only accounts for
\(O(X^{3/7}\log X)\) logarithmic prime-root mass, or \(O(X^{3/7})\)
distinct prime roots in this degree range. This gives a vanishing
relative bound in every fixed-ratio root window, and \(o(H/\log Y)\)
in the shorter windows stated above. The same estimate makes these
exceptions negligible in the prime logarithmic measure: on successive
dyadic intervals their weighted totals are \(O(X^{-1/14}\log X)\).

For the fifth-root bound refine the constants on
\([\alpha X,\beta X)\), where \(\alpha=3/2,\beta=7/4\),
\(\delta=\sqrt\beta-\sqrt\alpha\). The primes below
\(B_6=(\alpha X)^{1/6}\) cost \(o(\sqrt X)\) by the same argument.
For \(B_6<p\le C_6=(\beta X)^{1/6}\) use \(b\le p-1\).
For \(p>C_6\) but \(p\le n^{1/5}\) use \(b\le\beta X/p^5\) since
\(e\ge5\). Charge at most \(\varphi(h)\log(p+1)\) for each primitive
index and use
\(\sum_{h\le z,\ h\ {\rm odd}}\varphi(h)=2z^2/\pi^2+O(z\log(2z))\).
This elementary asymptotic follows by Möbius inversion and summing
odd integers, as in #577. Partial summation with \(\vartheta(x)\sim x\)
without any sector restriction gives total cost at most
\[
 \left[\frac{2}{\pi^2}
   \left(\frac{\sqrt\beta-\sqrt\alpha}{3}
                +\frac{\sqrt\beta}{9}\right)+o(1)\right]\sqrt X.
\]
The first term comes from the finite \(p^2\log p\) range; the
second from bounding the \(p^{-10}\log p\) tail by its full sum.
Errors are \(o(\sqrt X)\): over the finite interval the totient
error is \(O(X^{1/3}\log^2 X)\); over the tail it is bounded by
\(O(X\log X\sum_{m>C_6}\log(m+1)m^{-5})\).
Prime-root logarithmic mass is \((\delta+o(1))\sqrt X\).
Thus the exceptional fraction is at most
\((2/\pi^2)(1/3+\sqrt\beta/(9\delta))+o(1)<0.38\).
For the strict margin one can use
\(\pi>3.14,\sqrt\beta<1.323,\delta>0.0981\).

## 4. Positive witnesses, and which density input is used

If a probe is a unit nonsquare, the positive normalized integer
discriminant product has negative Legendre character at the probe
after removing the even probe valuation. This follows from the
derivative resultant, the rational square prefactor, and positivity
of cyclotomic norms at all odd conductors (complex conjugate pairs;
irreducibility gives no zero). Thus at least one geometric norm prime
has **odd actual discriminant valuation**. Removing the exceptional
prime roots in the budget of Section 3 forces such a prime beyond the
chosen cutoff. This proves the logarithmic sixth-root assertion using
Sections 1–2 alone.

For the stronger moving-window assertions, use the \(P(t)=t^2\),
\(A=4\), \(t=1\) or \(3\bmod4\) instances of the paper argument in
[#61](https://github.com/porarrirr/yamamura-conjecture/pull/61).
That result gives absolute \(o(H/\log Y)\) prime roots with no band-2
unit nonsquare in any window \(Y^\epsilon\le H\le Y\).
Its hypotheses matter: the choice of exponent is fixed after the
error tolerance, the number of detector primes is fixed, and the
CRT modulus is \(o(H)\); it is not a one-point selector. In particular:
the proof first uses prime progression counts and a fixed radical
extension to obtain detector primes of size \(X_0\) with a private
prime \(r_i\) dividing the order of 2 and a factor \(Q_i>X_0^{0.55}\)
also in the order. The private coordinates are disjoint. Character
second moments on the \(Q_i\)-subgroup give positive mass for each
sign in the \(r_i\) coordinate, except a small bad base mass; CRT
then makes the conditional misses multiplicative. Interval
Brun–Titchmarsh converts the small proportion of reduced residue
classes to an absolute prime-root bound. The argument uses fixed
parameters before \(Y\to\infty\), and does not assume a short-window
PNT. In Q3 or \([Y,cY]\), PNT at fixed ratio supplies the denominator.

This specific paper-theorem dependency is not claimed as a new or
formally verified density result. What is new in the moving-window
conclusion is that the single *all-prime* budget applies to the
actual odd valuations no matter which probe succeeds. The
logarithmic proof in Sections 1–2 does not depend on #61 at all.

## Reproduction

    python3 Yamamura/Research/check_infinite_band_two_detectors.py
    lake env lean Yamamura/Research/InfiniteBandTwoDetectors.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The finite replay certifies 12 distinct detector primes, 302 opposite
signs, seven independent actual normalized folds, and the rational
margin. Lean verifies existence of the detector divisor and inversion
of the geometric numerator. The density, field-valuation and
analytic estimates are paper mathematics, not linked Lean endpoints.

## Lean verification status

`Yamamura.Research.InfiniteBandTwoDetectors` compiles under Lean 4.36 and is kernel-checked: existence of a 3-mod-4 prime divisor of `(2^l+1)/3` for `l ≡ 1 mod 4`, its exact order-l detector property, inversion opposite-sign pairing, and the exact rational margins. Registered as graph node `infinite-band-two-detectors-input`. The logarithmic flow density argument and the moving-window conclusions remain unformalized.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.InfiniteBandTwoDetectors` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,200 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).
