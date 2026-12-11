# The actual Band-3 inverse selector is a synchronized trace gcd

Refs [scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7591278925), #202, #394, #515 and #586. Exploration; no changes to the target, endpoint or graph. The general root-multiset inverse formula (including the possible root 1) is already in #394. The delta here is the exact Band-3 gcd, its strong divisibility and small-gcd bound, the combined obstruction to inverse-only selection, and a shifted-period route that works even in an inert quadratic.

## 1. The full Band-3 criterion

Let \(n=s^2>1\) be odd, \(S_n(X)=1+X+\cdots+X^{n-1}\), and let \(p>3\) be prime in Band 3, \(3p^e\le n<4p^e\), \(e\ge1\). The scaled \(F_n\) reduces to \(H_3(X^{p^e})\), with \(H_3(X)=X+X^2/2+X^3/3\). The monic quadratic of its nonzero roots is
\[
 K_3(X)=X^2+\tfrac32 X+3,\qquad \alpha+\beta=-3/2,\quad\alpha\beta=3.
\]
The resultant sign for the full discriminant is the unit squareclass of
\(S_n(\alpha)S_n(\beta)\) in \(\mathbb F_p\) (a repeated root is counted twice). Indeed \(n\operatorname{Res}(S_n,F_n)=\operatorname{disc}(F_n)\); the factor \(n p^{-e(n-1)}\) is a rational square. Frobenius permutes the roots of \(S_n\) with multiplicities. The monomial's product is 1, and the scalar \(3^{-(n-1)}\) is square, leaving exactly the indicated quadratic product. The argument also holds if \(p\mid n\), except that a zero product is not a unit witness.

Put \(M=(n+1)/2\), which is odd, and define the integer sequence \(T_0=2,\ T_1=-3,\ T_{m+2}=-3T_{m+1}-12T_m\). In characteristic zero and also modulo \(p\), \(T_m=(2\alpha)^m+(2\beta)^m\). Define
\[
 G_m=\gcd(3^m+1,T_m).
\]
A **simultaneous inverse probe** means \(\alpha^{n+1}=\beta^{n+1}=1\), in the splitting field. Outside \(p=11\), where a root equals 1, this probe has a unit nonsquare sign **if and only if**
\[
 p\equiv7\pmod{12},\qquad p\mid G_M
\]
in Band 3. Proof: at roots other than 1, \(S_n(x)=-x^{-1}\), so the product is \(1/3\). A negative sign means \((3/p)=-1\). Under simultaneous inversion, \(3^M=\alpha^M\beta^M\in\{1,-1\}\); \(3^M\ne1\) since \(M\) is odd and 3 is a nonsquare. Thus \(\alpha^M,\beta^M\) are opposite signs and \(T_M=0\bmod p\). Euler's character applied to \(3^M=-1\) implies \(p\equiv3\bmod4\); combined with \((3/p)=-1\) this is \(p\equiv7\bmod12\). Conversely, \(p\mid G_M\) gives sum zero and product \(-1\) for \(\alpha^M,\beta^M\); hence they are \(1,-1\) in some order and both satisfy the period. Neither Frobenius swapping the two roots (inert case), nor a repeated root (the prime 13), can have opposite powers in the prime field. Thus the negative inverse selector excludes inert and ramified primes *exactly*, not merely by an example. The congruence forces the negative unit sign.

**The shared-root exception \(p=11\):** \(K_3=(X-1)(X-3)\) in \(\mathbb F_{11}[X]\), and 3 has order 5. The contribution at 1 is \(S_n(1)=n\bmod11\), not \(-1\). For an odd square in this band, the product is a unit nonsquare exactly when \(11\nmid s\) and \(s\equiv\pm2\bmod5\); indeed the square exponents modulo 5 are 0,1,4, with \(S_n(3)\) residues \(0,1,7\) respectively. On the negative classes both roots have the prescribed inverse period. This branch is separate from \(G_M\).

## 2. Strong divisibility and the obstruction to short cofactor selection

In \(K=\mathbb Q(\sqrt{-39})\), set \(u=-3,\ v=-\alpha/\beta=1+\alpha/2\). For odd \(m\),
\[
 u^m-1=-(3^m+1),\qquad v^m-1=-T_m/(2^m\beta^m).
\]
Outside 2,3 the denominator is a unit, since \(2\alpha,2\beta\) are algebraic integers of norm 12. In the quadratic algebra modulo \(p^a\), the same equivalence holds: \(p^a\mid G_m\) iff \(u^m=v^m=1\). All odd \(G_m\) are prime to 2,3 (\(T_m\) is odd for \(m\ge1\), and \(3^m+1\equiv1\bmod3\)). The simultaneous period criterion, applied at each prime power, gives the **exact** identity
\[
 \gcd(G_m,G_{\tilde m})=G_{\gcd(m,\tilde m)}\quad(m,\tilde m>0\text{ odd}).
\]
For \(p\mid G_m\), the roots split distinctly by the opposite powers argument. Let \(d\) be the lcm of the orders of \(u,v\bmod p\) in either split copy (the other sends \(v\) to \(v^{-1}\)). This rank divides \(m\). It is also the lcm of \(\operatorname{ord}_p(\alpha^2),\operatorname{ord}_p(\beta^2)\): \(u^2=\alpha^2\beta^2,\ v^2=\alpha^2/\beta^2\), and the four elements have odd order, so squaring does not change the subgroup generated. Equivalently, taking square roots of the products is permitted in their common odd-order subgroup. For odd \(m\) divisible by \(d\), ordinary LTE in the split \(p\)-adic field yields
\[
 v_p(G_m)=v_p(G_d)+v_p(m/d);
\]
if \(d\nmid m\), the valuation is zero. This also follows by taking the minimum of the corresponding valuations for \(u\) and \(v\).

For square \(n\), every prime factor of \(M\) is \(1\bmod4\) by \(s^2\equiv-1\bmod q\). Thus any rank \(d\mid M\) is odd, \(3\nmid d\); \(d\ne1\) because \(G_1=1\), so \(d\ge5\) (in fact \(d\ge17\) because \(G_5=G_{13}=1\)). For a negative inverse detector outside 11, write \(M=dr,\ p=2dk+1\). Since \(p\equiv7\bmod12\), \(k\equiv3\bmod6\). Exactly at depth 1, band alignment is equivalent to \(3k<r\le4k\): the literal inequalities give \(2d(r-3k)\ge4\) and \(2d(r-4k)<5\). At depth \(e\ge2\), \(p\ge6d+1\) forces \(2dr-1\ge3(6d+1)^2\), hence \(r>54d+18\). In particular \(r=1,5,13,17,25,37,41,61\) are excluded at every depth: none admits \(k\equiv3\bmod6\) in \([r/4,r/3)\), and all are below the depth-two bound.

**Subexponential size.** Apply the number-field logarithmic gcd bound of [Corvaja–Zannier, Corollary 1, (1.3)](https://arxiv.org/abs/math/0311030) to \((u^m,v^m)\). The pair is multiplicatively independent: a relation first gives exponent zero on \(u\) by the norm (\(N(u)=9\), \(N(v)=1\)), then on \(v\) because it is not a root of unity (its trace \(5/4\) is not integral). These are fixed S-units outside 2,3, so the theorem bounds their logarithmic gcd by \(o(m)\); their heights grow linearly. The nonarchimedean contribution outside 2,3 is exactly \(\log G_m\) with the standard field-normalized absolute values, since multiplying by the displayed unit does not change local valuations and each rational valuation sums with local degrees to its rational weight. All discarded contributions are nonnegative in the logarithmic gcd convention. In particular a large prime in this selector must have \(d/\log p\to\infty\), by \(p\mid G_d\). This is only an upper bound on the gcd, not a prime existence or band-alignment theorem.

## 3. Genuine escape by shifted periods

For \(p\ne11\), if \(x^{n+j}=1\) at *both* roots, then \(x^j S_n(x)=-S_j(x)\) at each. The product squareclass is therefore that of \(3^j S_j(\alpha)S_j(\beta)\). For \(j=2\) the product at exponent 2 is \(5/2\), giving character \((10/p)\); for \(j=3\) it is \(13/4\), giving \((39/p)\). These follow directly from the root sum/product and \(1+x+x^2=-2-x/2\) at the roots. In particular \(j=3\) works at an **inert** prime \(p\equiv1\bmod4\) (since \((-39/p)=-1\) there implies \((39/p)=-1\)), if the period and band align. This is impossible for \(j=1\).

For the inert \(j=3\) selector the sector narrows further on odd squares. Since \(n+3\equiv4\bmod8\), the 2-part of the order of \(\alpha\) is at most 4. At an inert prime \(p\equiv1\bmod4\), \(\alpha^{p+1}=3\), and \(p+1\) has 2-adic valuation 1. Thus the 2-part of the order of 3 is at most 2, which is strictly smaller than the 2-part of \(p-1\). Hence \((3/p)=1\), \(p\equiv1\bmod12\), and the inert condition forces \((13/p)=-1\). This does not itself guarantee the period.

The same S-unit theorem also excludes a uniformly logarithmic-size simultaneous period even for these shifted routes. Apply it to \((\alpha^t,\beta^t)\), which are multiplicatively independent: taking norms in a putative relation makes the exponents opposite and \(\alpha/\beta\) is not a root of unity. For \(p>3\), \(p\ne13\), if both roots have period \(t\), then both \(p\)-adic reductions of these quantities are 1 at each place above \(p\). Their logarithmic gcd therefore contributes at least \(\log p\). Applying the theorem at the *least* simultaneous period (not at the usually much larger \(n+j\)) shows that this least period divided by \(\log p\) tends to infinity as such primes grow. No effective lower bound beyond this asymptotic statement is claimed.

Exact strict-Q3 examples, with resultants of the normalized actual \(F_n\) modulo \(p\):
| root \(s\) | \(p,e\) | offset \(j\) | joint order | scaled resultant |
|---:|---:|---:|---:|---:|
|1815|103,3|1|34|3|
|223|11,4|1|5|6|
|56911|179,4|2|801|97|
|1360557|877,4|3|384564|229|

At \(1815^2\), an exhaustive exact sieve rules out **every** inverse Band-2 candidate of #586; thus the split Band-3 selector can genuinely rescue a miss. At \(1360557^2\), \(p=877\) is inert, and the exact offset-3 period yields nonsquareness where inverse Band 3 cannot ever succeed.

Each of the four fixed prime/congruence witnesses gives infinitely many genuine strict-Q3 odd composite squares. Fix the root residue modulo twice the joint order; for \(p=11\) also fix it modulo 11 to be nonzero. Since \(\log_2 p\) is irrational, infinitely many \(e\) have \(1.02<p^e/2^{\lfloor e\log_2 p\rfloor}<1.05\). Taking \(3.1<n/p^e<3.2\) then puts \(n\) strictly in Q3 of the next dyadic block (product window lies inside \((3,3.5)\)), and in Band 3. The root windows grow without bound, so CRT additionally makes the root a multiple of any suitable fixed auxiliary prime in infinitely many such windows. These are aligned infinite families, not a density or pointwise universality claim.

## Verification and open part

The Lean module checks trace recurrence, exponent/opposite-sign implications, no conjugate swapping, strong simultaneous-order divisibility, offset constants and cofactor inequalities. Splitting over the number field, LTE/CZ and full discriminant assembly are mathematical prose. The exact checker uses the 2 by 2 multiplication determinant of the actual quadratic, binary geometric sums, prime-power period checks, and a complete sieve for the Band-2 inverse at \(1815^2\).

Run `python3 Yamamura/Research/check_third_band_inverse_trace.py`, `lake env lean Yamamura/Research/ThirdBandInverseTrace.lean`, `python3 -m unittest discover -s tests` and `python3 scripts/verify.py`. The next pointwise requirement is existence and alignment of a shifted-period prime in a degree-dependent sector, or a non-period-based proof; the [combined inverse-only obstruction](../failures/third-band-inverse-only.md) rules out simply swapping Band 2 for Band 3.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.ThirdBandInverseTrace` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,196 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.ThirdBandInverseTrace` compiles under Lean 4.36 and is kernel-checked: the integral trace pair recurrence, double-period/trace equivalence reducing inverse probes to the gcd `G_M = gcd(3^M+1, T_M)`, no-interchange of opposite powers, and simultaneous-period gcd arithmetic. Registered as graph node `third-band-inverse-trace-input`. The S-unit application, local-to-global assembly, and degree-adaptive selection remain unformalized.
