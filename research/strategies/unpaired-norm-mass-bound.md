# Quadratic-scale actual norm mass after conjugate pairing

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1)
([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7552001591)),
[#433](https://github.com/porarrirr/yamamura-conjecture/pull/433) (involution stripping),
[#373](https://github.com/porarrirr/yamamura-conjecture/pull/373),
[#397](https://github.com/porarrirr/yamamura-conjecture/pull/397).
This concerns actual harmonic norms, not seed characters or congruence families.

Fix odd \(n\ge3\), \(d>1\) dividing \(n\), \(L=\operatorname{lcm}(1,\ldots,n)\),
\(\zeta=\zeta_d\), \(O=\mathbf Z[\zeta]\), \(A=L F_n(\zeta)\), \(I=(A)\), and
\(J=I+\overline I\). Write \(N=\varphi(d)\), \(R_d=|O/I|\),
and \(E_d=|O/I|/|O/J|=|J/I|\). The prime-ideal valuation in the
integral ideal \(IJ^{-1}\) is \((v_{\mathfrak p}(A)-v_{\overline{\mathfrak p}}(A))_+\).
Thus each complex-conjugate pair contributes on at most one side.
For a rational prime \(p\nmid d\), \(v_p(|O/J|)\) is even: exchanged prime ideals
have equal valuations and residue degrees, and a fixed prime ideal has even
residue degree since its Frobenius subgroup contains nonidentity conjugation.
No such simplification is assumed at ramified primes.

## 1. A finite bound for every odd degree and conductor

Let \(\mathcal B\) be any nonempty set of distinct primes \(p\le n\) whose
largest power \(b_p=p^{a_p}\le n\) satisfies \(2b_p>n\). If
\(b_p\equiv c\pmod d\) for all \(p\in\mathcal B\), set \(B=\prod_{p\in\mathcal B}p\).
Then
\[
                         E_d \ \ge\ (B/2)^N.                    \tag{1}
\]
Indeed \(A\equiv u_p\zeta^{b_p}\pmod{pO}\), with \(u_p=L/b_p\) a unit
modulo \(p\); all other terms have a factor of \(p\).
It follows that \(\Delta=(A-\zeta^{2c}\overline A)/B\in O\).
Since \(A\) is a unit modulo every selected \(p\), \(B\) is invertible modulo
\(I\) and hence modulo \(J\). Thus \(\Delta\in J\). At every embedding
\(|\Delta|\le 2|A|/B\). The next paragraph proves \(\Delta\ne0\); then
\(|O/J|\le |O/(\Delta)|\le (2/B)^N R_d\), as required.
A single prime \(n/2<p\le n\) (Bertrand) already gives \(E_d>(n/4)^N\).
Grouping all usable primes by \(c\) allows stronger bounds at small conductors.

**Nonvanishing for every integer rotation.** For \(z^n=1\), \(z\ne1\),
write \(z=e^{i\theta}\). Integrating the finite geometric sum gives
\[
 F_n(z)=1+\int_0^1(1-t^n)z/(1-tz)\,dt.
\]
Its imaginary part has the strict sign of \(\sin\theta\) when
\(\sin\theta\ne0\); its real part is \(\ge1-\log 2>0\) since
\((u-t)/(1-2tu+t^2)\) is increasing in \(u=\cos\theta\) for \(0\le t<1\)
and its value at \(u=-1\) is \(-1/(1+t)\).
If \(F_n(\zeta)=\zeta^mF_n(\overline\zeta)\), Galois conjugation gives the
same relation at all primitive \(d\)-th roots. The sign of the imaginary part
of \(F_n(z)/\overline{F_n(z)}\) is the strict sign of \(\sin\theta\).
Take \(z=e^{2\pi i2^j/d}\) for every \(j\ge0\). Then \(1/d\) and
\((m\bmod d)/d\) have the same binary digits, since the sign records whether
the fractional part of the \(2^j\) multiple is below or above \(1/2\).
The degenerate residue \(m=0\pmod d\) already contradicts the strict sign at
\(z=e^{2\pi i/d}\). Thus \(m\equiv1\pmod d\). But
\[
 \frac{F_n(z)-z F_n(\bar z)}{1-z}
   =1-\int_0^1 \frac{(1-t^n)(1+t)}{1-2t\cos\theta+t^2}\,dt.
\]
The integral is strictly increasing in \(\cos\theta\). For \(d\ge5\) the
two primitive roots \(\zeta_d,\zeta_d^2\) have different cosines, so the
integral cannot be \(1\) at both. For \(d=3\) it is strictly \(<1\), by
\((1+t)/(1+t+t^2)<1\) for \(t>0\).

## 2. Short simultaneous combinations: the quadratic-scale bound

Let \(k\ge1\) with \(2k\le N\). Suppose there exists a prime
\(n/2<p_0\le n\) with \(k\le (2p_0\bmod d)\le N-k\).
Let \(\mathcal P\) be any set of primes \(n/2<p\le n\), and define
\[
 t_p=2p\bmod d,\quad w_p=\max(0,k-\min(t_p,d-t_p)),\quad
 M=\prod_{p\in\mathcal P}p,\qquad W=\prod_{p\in\mathcal P}p^{w_p}.
\]
Then
\[
                  E_d \ \ge\ \left(\frac{W^{1/(2k)}}{2k}\right)^N. \tag{2}
\]
One may replace \(W\) with the product of \(p^{2k-r_p}\), where \(r_p\)
is the exact rank modulo \(p\) of the linear map below.

**Proof.** Consider the map from \(2k\) integer coefficients of \(U,V\) of
degrees \(<k\) to \(UA+V\bar A\in O\). Modulo a selected prime, strip the
unit \(u_p\zeta^{-p}\); the image is spanned by monomials on two cyclic
length-\(k\) intervals in \(\mathbf Z/d\). Their union has size \(2k-w_p\)
because \(2k\le N\le d\). The image modulo \(p\) has at most
\(p^{2k-w_p}\) elements. At \(p_0\) the two intervals are disjoint and inside
\(0,\ldots,N-1\), giving \(2k\) members of the power basis. This proves the
integer map is injective: divide a hypothetical nonzero relation by the
common power of \(p_0\) of its coefficients and reduce modulo \(p_0\).
An unrestricted two-copy short-vector argument would not rule out a zero image.

Put \(T=\lfloor (M^{2k}/W)^{1/(2k)}\rfloor\). The grid
\(\{0,\ldots,T\}^{2k}\) has more elements than the image modulo \(MO\)
by the Chinese remainder theorem. Subtract two distinct points with the
same image to get coefficients bounded by \(T\) with \(0\ne UA+V\bar A\in MO\).
By the unit argument above, \(\Delta=(UA+V\bar A)/M\in J\). At each embedding,
\[
 |\Delta|\le (2kT/M)|A|\le (2k/W^{1/(2k)})|A|.
\]
Multiplication and ideal inclusion prove (2).

**Primitive upper conductor, all sufficiently large odd \(n\).**
Set \(d=n\) and fix \(0<\eta<1/2\), taking
\(k=\lfloor(1/2-\eta)\varphi(n)\rfloor\).
A prime \(p_0\) exists in \([(n+k)/2,(n+N-k)/2]\) eventually:
the interval has length \(\gg_\eta\varphi(n)\), and
\(\varphi(n)\ge n/(1+\log_2 n)\) by ordering the distinct prime factors
\(p_i\ge i+1\) and multiplying their bounds on \(1-1/p_i\).
The classical prime number theorem with de la Vallée Poussin error for
\(\vartheta\) is enough (see [Fiori–Kadiri–Swidinsky](https://arxiv.org/abs/2211.00840)
for an effective version).
With \(\mathcal P=(n/2,n]\cap\mathbb P\), the weight is
\(\max(0,k-\min(2x-n,2n-2x))\). It is supported on two triangles of base
\(k/2\) and height \(k\), for a total integral \(k^2/2\).
Partial summation and the uniform error on \([n/2,n]\) give
\[
 \log W=\tfrac12 k^2+O(kn e^{-c\sqrt{\log n}})=(\tfrac12+o(1))k^2 .
\]
Thus \(\log E_n\ge(\tfrac18-\tfrac14\eta-o(1))\varphi(n)^2\)
by (2), since \(N\log(2k)=o(N^2)\). As \(\eta>0\) was arbitrary,
\[
             \liminf_{n\ {\rm odd},\,n\to\infty}
             \frac{\log E_n}{\varphi(n)^2}\ \ge\ \frac18.           \tag{3}
\]
This is pointwise for sufficiently large odd \(n\), not a density statement.
It needs no prime distribution in arithmetic progressions or GRH.

## 3. Consequences for the remaining cancellation obligation

At an odd square \(n\), the discriminant squareclass is that of
\(P_n=\prod_{d\mid n,d>1}R_d\): use \(F'_n=G_n\), the square leading
scalar \(1/n\), the positive sign for odd squares, and the even exponent \(n-1\) of \(L\). Define
\[
 U_n=E_n/\gcd\bigl(E_n,\prod_{d\mid n,\ 1<d<n}E_d\bigr).
\]
For every \(p\nmid n\), if \(P_n\) is square then \(v_p(U_n)\) is even:
it is the positive part of the difference of two equally paritied exponents.
It is actual unmatched mass after removing conjugate-pair parts from both
blocks. Ramified primes must be treated separately.

For \(n=q^2\) with \(q\) an odd prime, \(q\) divides neither norm because
\(q^2\) is the sole index at its maximal denominator level. We get
\[
 \log U_{q^2}\ge\log E_{q^2}-\log R_q\ge(1/8-o(1))q^4,
\]
where \(\log R_q\le(q-1)\log(L(1+H_{q^2}))=O(q^3)\).
Thus a hypothetical square requires an actual **square divisor of the
unpaired upper norm** of size at least \(\exp((1/8-o(1))q^4)\).
Here \(\log L=\psi(q^2)=O(q^2)\) by the same PNT. The smaller conductor cannot explain it. This applies to every sufficiently
large prime square in the third dyadic quartile. For composite roots
(1)–(3) and the \(p\nmid n\) implication still hold, but lower conductors
can account for more mass.

**The prime-square even-surplus budget splits into two specific mechanisms.**
Use the primitive-support exclusion of
[#69](https://github.com/porarrirr/yamamura-conjecture/pull/69) or
[#253](https://github.com/porarrirr/yamamura-conjecture/pull/253):
for \(p\mid R_{q^2}\), \(p\ne q\), and
\(f=\operatorname{ord}_{q^2}(p)=\operatorname{ord}_{q}(p)\).
Indeed the defect \(J\) in #253 would be \(q\) if the orders differed,
violating \(J(J+1)\operatorname{ord}_{q}(p)\le q^2\).
For this sentence \(J\) denotes the integer lifting defect of #253, not the
pair ideal above. If \(f\) is even, complex conjugation lies in the cyclic
Frobenius group in \((\mathbf Z/q^2)^\times\), so the unpaired upper
valuation is zero. For odd \(f\), let \(a_1,\ldots,a_t\) be the positive
prime-ideal exponents in the unpaired upper ideal over \(p\). Then
\(v_p(E_{q^2})=f\sum_i a_i\), and \(v_p(E_q)=fb_p\) for some \(b_p\ge0\)
because the residue degree is the same in both conductors.
If the discriminant is square, \((\sum_i a_i-b_p)_+\) is even, and
\[
 \frac{v_p(U_{q^2})}{2f}
 \ \le\ \sum_i \left\lfloor a_i/2\right\rfloor
     + \left\lfloor\frac{\#\{i:\ a_i\text{ odd}\}}2\right\rfloor .
\]
The first summand is repeated depth in a single coordinate; the second
pairs the leftover odd depths at distinct nonconjugate prime ideals.
This identifies two exact budgets, not merely two possibilities. In
particular an upper bound on the sum of both log-weighted budgets
(including the factor \(2f\log p\)) below \((1/8-o(1))q^4\)
would contradict squareness. No estimate of the required strength is given.
For composite roots the two residue degrees need not agree, and one must
not use this coordinate-count identity to compare complementary blocks.

More generally,
\(\log U_n\ge \log E_n-(n-1-\varphi(n))\log(L(1+H_n))\) by
\(\sum_{d\mid n}\varphi(d)=n\). Since \(\log L\sim n\), this gives
\(\log U_n\gg n^2\) even for composite roots along any sequence with
\(\varphi(n)/n\ge 2\sqrt6-4+\epsilon\) for fixed \(\epsilon>0\);
the threshold solves \(t^2/8=1-t\). This bound includes the ramified mass;
only the prime-to-\(n\) part of \(U_n\) is forced to be square in general.

**What is still missing.** Large norm mass need not be odd mass. To finish the
prime-square argument it suffices to upper-bound the even surplus in the
actual upper conductor after removing conjugate pairs and lower-conductor
mass below the stated bound, or independently prove one odd total valuation.
The even excess can reside in repeated depths at a single prime ideal, or in
two nonconjugate ideals above one rational prime. Neither has been bounded
sufficiently here. In the composite case one must additionally control lower
blocks and ramification. No final theorem, new finite coverage or graph promotion.

For clarity, the logical obstruction is real even in cyclotomic fields:
in \(\mathbf Q(\zeta_3)\), \(2-\zeta_3\) generates one prime above \(7\),
and its conjugate generates the other. Replacing \(A\) by
\((2-\zeta_3)^{2a}\) gives \(J=O\) and arbitrarily large square
\(E=7^{2a}\), with none of its mass removed by conjugation. This is an
algebraic check on the inference, not a model for the actual harmonic values.

**Verification.** Run the committed Python checker with SymPy and
the project verifier with Lean/Mathlib 4.36. The Lean module checks the
generic coefficient-grid pigeonhole step, Bézout cancellation, the product
inequality, even-surplus decomposition and dyadic rigidity; the full
cyclotomic, integral and prime-counting bridges remain prose proofs. The next formal goal is the
rank bound modulo a band-one prime using the power basis of
\(\mathbf Z[X]/\Phi_d\), then the ideal-index comparison.

## Lean verification status

`Yamamura.Research.UnpairedNormMass` compiles under Lean 4.36 and is kernel-checked: ideal cancellation via Bézout witnesses, pointwise product bounds without height factors, coefficient-grid collision pigeonhole, and dyadic shift range. Registered as graph node `unpaired-norm-mass-input`. Modular power-basis rank, ideal-index comparison, and PNT bridges remain unformalized.
