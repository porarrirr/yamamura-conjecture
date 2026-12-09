# A large prime-to-degree square surplus in the near-top conductor block

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1)
([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7552645082)),
[#396](https://github.com/porarrirr/yamamura-conjecture/pull/396),
[#433](https://github.com/porarrirr/yamamura-conjecture/pull/433),
[#447](https://github.com/porarrirr/yamamura-conjecture/pull/447).
Mathematical research, target/exploration. This is a pointwise consequence of
actual norms, not a density claim, a fixed-prime certificate, or a final result.

Let \(n=s^2>1\) be odd, \(L=\operatorname{lcm}(1,\ldots,n)\),
\(R_d=|N_{\mathbf Q(\zeta_d)/\mathbf Q}(LF_n(\zeta_d))|\) for \(d\mid n,\ d>1\).
Let \(E_d=R_d/N((LF_n(\zeta_d),LF_n(\overline{\zeta_d})))\)
be the actual norm after removing the common conjugate ideal, as in #447.
For a positive integer \(A\) write \(A^{(n)}=\prod_{p\nmid n}p^{v_p(A)}\).
Use natural logarithms and, for sufficiently large \(n\), set
\[
 H=\log\log n,\qquad Y=\exp(3H\log H),\qquad
 B=\{d\mid n:\ d>1,\ n/d<Y\}.
\]
Put \(X=(\prod_{d\in B}E_d)^{(n)}\), \(Z=(\prod_{d\notin B,\,d\mid n,\,d>1}E_d)^{(n)}\),
and \(U=X/\gcd(X,Z)\).

**Theorem.** Uniformly as odd squares \(n\) tend to infinity,
\[
 \log U\ \ge\
  \bigl(\tfrac18-o(1)\bigr)n\varphi(n)
                      \prod_{p^a\parallel n}(1-p^{-a})
  \ \ge\ \bigl(\tfrac1{\pi^2}-o(1)\bigr)n\varphi(n).                  \tag{1}
\]
If the discriminant is a rational square, then \(U\) is a square integer.
Thus neither primes dividing \(n\) nor the conductors \(d\le n/Y\) can
explain the leading mass in this necessary square. No restriction
\(\varphi(n)/n>0.899\ldots\) or largeness of the least prime divisor is imposed.
For \(n=q^2\), \(q\) prime, eventually \(B=\{q^2\}\) and (1) agrees with #447's
leading scale. The block can have multiple high conductors for composite roots.

## 1. Count all periods in the short-vector overlap

Use the finite #447 bound
\[
 \log E_d \ge
 N\left(\frac{\log W}{2k}-\log(2k)\right),\quad N=\varphi(d),
\]
where \(k\ge1,\ 2k\le N\),
\(W=\prod_{n/2<p\le n}p^{w_p}\), and
\(w_p=(k-\operatorname{dist}(2p,d\mathbf Z))_+\).
The hypothesis of that bound is a prime \(p_0\in(n/2,n]\) with
\(k\le (2p_0\bmod d)\le N-k\); it makes the integer map on coefficients
injective and is not optional.

The finite argument is short. Write \(A=LF_n(\zeta_d)\). For any
\(p\in(n/2,n]\), \(A\bmod p\) is a scalar unit times \(\zeta_d^p\).
The rank modulo \(p\) of the map \((U,V)\mapsto UA+V\bar A\), from
polynomials of degree \(<k\) in \(\zeta_d\), is at most \(2k-w_p\):
after dividing a unit the two sets of columns are shifted length-\(k\)
intervals modulo \(d\). At \(p_0\) they are disjoint inside the standard
power basis, so the characteristic-zero map is injective.
If \(M=\prod_{n/2<p\le n}p\), its image modulo \(M\) has size at most
\(M^{2k}/W\). Pigeonhole on the coefficient box
\([0,\lfloor M/W^{1/(2k)}\rfloor]^{2k}\) gives two distinct vectors with
the same image modulo \(M\). Their difference represents a nonzero
\(\Delta=(UA+V\bar A)/M\) in the common conjugate ideal (because \(A\)
is a unit modulo \(M\)); each archimedean absolute value of \(\Delta\)
is at most \(2k|A|/W^{1/(2k)}\). Taking norms proves the inequality.

Fix \(0<\eta<1/2\). For all \(d\in B\) take
\(k=\lfloor(1/2-\eta)N\rfloor\).
By [Rosser–Schoenfeld, Theorem 15](https://projecteuclid.org/journals/illinois-journal-of-mathematics/volume-6/issue-1/Approximate-formulas-for-some-functions-of-prime-numbers/10.1215/ijm/1255631807.full),
\(N\gg d/\log\log d\). Hence uniformly in this block
\(N\gg n/(YH)\), and \(n/(YH)\) is much larger than
\(n\exp(-c\sqrt{\log n})\) for every fixed \(c>0\).
A prime in \([(n+k)/2,(n+N-k)/2]\) therefore exists for all sufficiently
large \(n\) by the quantitative PNT; this interval has length \(\gg_\eta N\)
and gives the required residue. For the error term
\(\vartheta(x)=x+O(x e^{-c\sqrt{\log x}})\), see e.g.
[Visser, *Effective de la Vallée Poussin style bounds on the first Chebyshev function*](https://arxiv.org/abs/2211.00840).

As \(x\) traverses \([n/2,n]\), \(2x\) traverses **\(n/d\) complete
periods of length \(d\)**. Each interval of length \(d/2\) in \(x\) has
weight integral \(k^2/2\): the corresponding triangle in \(2x\) has base
\(2k\) and height \(k\). The total variation of the weight is
\(2k(n/d)\). Partial summation, including endpoints, consequently gives
\[
 \log W=\frac{n}{d}\frac{k^2}{2}
       +O\!\left(\frac nd k n e^{-c\sqrt{\log n}}\right)
       =(\tfrac12+o(1))\frac nd k^2                               \tag{2}
\]
uniformly in the block. The resulting error divided by the leading
term tends to zero uniformly. Also \(N\log(2k)=o((n/d)N^2)\)
uniformly, since \(N\gg n/(YH)\).
Letting the fixed \(\eta>0\) tend to zero proves the uniform bound
\[
           \log E_d \ge (\tfrac18-o(1))\frac nd \varphi(d)^2
                \qquad(d\in B).                                 \tag{3}
\]
For \(d=n\) one gets the original #447 bound; for proper high conductors
this retains the entire periodic multiplier \(n/d\), not just the two edges
of the interval.

## 2. Strip ramification without losing the lower bound

For the lower bound in \(X\) use only fully supported high conductors
\(B_*=\{d\in B:\operatorname{rad}(n)\mid d\}\). All primes dividing \(n\)
are wild there. Fix \(p\mid n\), \(a=v_p(n)\), \(e=\lfloor\log_p n\rfloor\),
\(j=v_p(d)\ge1\). At each primitive root of order \(d\), write the evaluation
as a tame root \(z\) times a primitive \(p^j\)-root. The exact fractional
valuation threshold of #396 gives
\[
 v_p(LF_n(z\xi))< e+a-2j+3.
\]
Indeed \(L/p^e\) is a unit and the valuation is either the tame integer
\(c_z\le e+a-2j+2\), or the threshold plus a strictly subunit positive
fraction; for the identity the threshold is one smaller.
The \(p=3\) nonidentity exception is harmless: its finite logarithm
\(X-X^2\) has no nonidentity nonzero zero, so the fractional digit is \(1/2\).
This cap does not bound tame-only factors at \(p\mid n\), which are not used
in the following lower estimate.

Multiplying over embeddings and using \(E_d\mid R_d\) gives
\[
 \sum_{d\in B_*}\sum_{p\mid n} v_p(E_d)\log p
 \le \sum_{d\in B_*}\varphi(d)\sum_{p\mid n}(e+a+1)\log p
 \le n(\omega(n)+2)\log n=O(n(\log n)^2).                        \tag{4}
\]
Here \(e,j,a\) depend on \(p\) and \(d\) where appropriate,
\(e\log p\le\log n\), and \(\sum a\log p=\log n\).
All other \(E_d^{(n)}\) are positive integers, so they can be omitted from
a lower bound for \(X\).

### A cap-only proof independent of the exact third digit

For completeness the above cap can also be obtained directly. Put \(A=p^eF_n\).
For \(z\ne1\) write \(M=n/p^j\), \(Q=z^{p^j}\), \(\eta=z^{p^{j-1}}\).
Then \(Q-1\) is a unit and \(Q^M=1\). In the difference \(A(z\xi)-A(z)\),
only indices \(p^k b\) with \(k<j,\ p\nmid b\) survive. For each such \(k\)
group \(b=b_0+p^{j-k}i\), with \(1\le b_0\le p^{j-k}\) prime to \(p\)
and \(0\le i<M\). If \(S_\ell=\sum_{i<M}Q^i i^\ell\), then \(S_0=0\)
and each \(S_\ell\) is divisible by \(M\) in the unramified ring:
shifting \(i\) by one gives
\((Q^{-1}-1)S_\ell=\sum_{h<\ell}\binom{\ell}{h}S_h-Q^{-1}M^\ell\)
for \(\ell\ge1\). In particular \(S_1=M/(Q-1)\).
Expanding \(1/(b_0+p^{j-k}i)\) now shows that the entire \(k<j-1\)
contribution has valuation at least \(e+a-2k\).
For \(k=j-1\), set \(T=e+a-2j+2\) and
\(\pi=\xi^{p^{j-1}}-1\), with valuation \(1/(p-1)\).
Modulo an error of valuation \(>T+1\), this top contribution is a unit
times \(p^T C(\pi)\), with
\[
 C(Y)=\sum_{b=1}^{p-1}\eta^b\frac{(1+Y)^b-1}{b^2}.
\]
It is enough that some coefficient of degree \(1,\ldots,p-2\) of \(C\)
is nonzero modulo \(p\). Otherwise \(\bar C(Y)=cY^{p-1}\).
Substitute \(Y=X-1\). In characteristic \(p\),
\((X-1)^{p-1}=\sum_{b=0}^{p-1}X^b\), so all nonconstant
coefficients \(\bar\eta^b/b^2\) would be equal.
Comparing \(b=1,2\) gives \(\bar\eta=4\in\mathbf F_p^\times\);
comparing \(b=1,p-1\) gives \(\bar\eta^{p-2}=1\).
It follows \(\bar\eta=1\), impossible for the tame nonidentity.
This elementary coefficient argument works also at \(p=3\).
The first surviving fractional digit is strictly in \((0,1)\), so the
valuation of the difference is strictly between \(T\) and \(T+1\).
The tame value \(A(z)\) has integral valuation (or infinity), and cannot
cancel it.

For \(z=1\), use \(\pi_0=\xi-1\), \(v_p(\pi_0)=1/\varphi(p^j)\), and
\(A'=p^e G_n\). The Taylor coefficient at index \(m\ge1\) in
\(A(1+\pi_0)-A(1)\) is \(p^e\binom{n}{m}/m\); the term has valuation at least
\(e+a-2v_p(m)+m/\varphi(p^j)\).
The unique minimum is \(m=p^j\), where equality follows from
\(\binom{n-1}{p^j-1}\equiv1\pmod p\). For \(v_p(m)<j\) the lower bound
already exceeds \(e+a-2j+2\). For \(b=v_p(m)-j\ge0\),
\(m/\varphi(p^j)\ge p^{b+1}/(p-1)\), and
\(p^b-1\ge b(p-1)\) gives strictness if \(b>0\); if \(b=0\) it is
strict unless \(m=p^j\). The resulting valuation
\(e+a-2j+1+1/(p-1)\) is nonintegral and again cannot cancel the tame value.
This proves the cap without the exact classification of the deep digits
(and recovers the same consequence of #396).

## 3. The complementary block has small total degree

Take \(u\) uniform modulo \(n\), \(g=\gcd(u,n)\) (with \(g=n\) at \(u=0\)).
The probability that \(n/g=d\) is exactly \(\varphi(d)/n\).
Let \(\delta=1/H\), \(y=\log n\), so \(\delta\le1/2\) for large \(n\).
For \(p^a\parallel n\) the Chinese remainder theorem makes the truncated
prime valuations independent. Telescoping their expectation using
\(\Pr(v_p(u)\ge j)=p^{-j}\) for \(1\le j\le a\) gives
\[
 \mathbf E g^\delta
  =\prod_{p^a\parallel n}\left[1+(1-p^{-\delta})
                                    \sum_{j=1}^a p^{-(1-\delta)j}\right].
\]
For \(p\le y\), the logarithm of a factor is at most
\(C\delta(\log p)/p\), by \(p^\delta\le e\),
\(1-e^{-t}\le t\), and the geometric sum. Their sum is \(O(1)\) since
\(\sum_{p\le y}(\log p)/p=O(\log y)\).
For \(p>y\) the logarithm is \(O(p^{-(1-\delta)})=O(1/y)\)
and there are at most \(\log n/\log y\) such divisors of \(n\).
Hence \(\mathbf E g^\delta=O(1)\) uniformly in \(n\), and Markov yields
\[
     \sum_{d\mid n,\, n/d\ge Y}\varphi(d)=O(n/H^3),\qquad
     \log Z=O(n^2/H^3).                                         \tag{5}
\]
For the last bound use \(E_d\le R_d\le(L(1+\sum_{j=1}^n1/j))^{\varphi(d)}\)
and \(\log L=\psi(n)=O(n)\).
The finite Markov bound at any threshold \(Y>0\) and \(0<\delta<1\)
is \(nY^{-\delta}\) times the displayed finite moment product.

## 4. Sum the high-conductor budgets and compare parities

The full weight over all fully supported conductors has an exact factorization:
\[
 \sum_{\substack{d\mid n\\\operatorname{rad}(n)\mid d}}\frac nd\,\varphi(d)^2
 = n\prod_{p^a\parallel n}
          \sum_{j=1}^a \frac{\varphi(p^j)^2}{p^j}
 = n\varphi(n)\prod_{p^a\parallel n}(1-p^{-a}).                  \tag{6}
\]
Indeed the local sum equals \((p-1)(p^a-1)/p\) by a finite geometric sum.
The portion outside \(B\) is at most \(n\sum_{d\notin B}\varphi(d)\)
using \(\varphi(d)\le d\), and thus is \(O(n^2/H^3)\) by (5).
Since \(n\) is an odd square, \(a\ge2\) and
\(\prod_{p^a\parallel n}(1-p^{-a})\ge\prod_{p\text{ odd}}(1-p^{-2})
=8/\pi^2\). Also \(\varphi(n)\gg n/H\).
Hence the errors in (4) and (5) are \(o(n\varphi(n))\).
Combine (3)–(6) and \(\log U\ge\log X-\log Z\) to get (1).

At \(p\nmid n\) the ideal \(I_d+\overline{I_d}\) has even norm valuation
for each \(d\) as in #447: swapped ideals contribute in pairs, fixed ideals
have even residue degree. For odd square \(n\), the discriminant has squareclass
\(\prod_{d\mid n,d>1}R_d\) (the sign is positive, \(n\) is square and \(n-1\)
is even). Therefore if the discriminant is square, \(XZ\) is square.
The positive difference of two exponents of equal parity is even, so
\(U=X/\gcd(X,Z)\) is square. This step is independent of any equality
between residue degrees in different conductors.

For implementation, the even surplus has an exact three-mechanism cap
without any common-residue-degree assumption. At \(p\nmid n\) write the
upper contribution as \(\sum_i f_i a_i\), where \(i\) runs over the prime-ideal
coordinates of the unpaired norms in \(B\), \(f_i\) are residue degrees and
\(a_i>0\) their depths. If \(U\) is square then
\[
 \frac{v_p(U)}2 \ \le\
 \sum_i f_i\left\lfloor a_i/2\right\rfloor+
 \sum_{i:\,a_i\ {\rm odd}}\left\lfloor f_i/2\right\rfloor+
 \left\lfloor\frac{\#\{i:\,a_i,\ f_i\ {\rm both\ odd}\}}2\right\rfloor. \tag{7}
\]
Indeed the right side is exactly \(\lfloor(\sum_i f_i a_i)/2\rfloor\)
after splitting each depth and then each odd slot's residue degree into
its even part and its parity. The three terms measure repeated depths,
the even part of the residue weights at odd depth, and pairings of the
remaining odd slots, respectively. For prime-square upper conductors the
conjugation strip removes even residue degrees and #447 compares the
two residue degrees directly; neither simplification is assumed here.
In particular one must not try to close the composite case using a bound
only for repeated depths and cross-orbit pairings while ignoring the
middle term.

### A growing excluded prime range

The quotient \(U\) is also prime to every \(p\le\log n/\log\log n\) for
all sufficiently large \(n\). This is the leading-band order test (cf.
[#445](https://github.com/porarrirr/yamamura-conjecture/pull/445)), applied
simultaneously to the complete high block, not a fixed-prime family.

We already stripped \(p\mid n\). For \(p\nmid n,\ p\le n\), put
\(e=\lfloor\log_p n\rfloor\) and \(m=\lfloor n/p^e\rfloor\le p-1\).
If \(p\mid R_d\), the reduction of a primitive order-\(d\) root \(\zeta\)
satisfies \(\sum_{i=1}^{m}(\zeta^{p^e})^i/i=0\). Since it is nonzero,
this is a root of a polynomial of degree \(m-1\). Its exact order is still
\(d\), so \(\operatorname{ord}_d(p)\le m-1\le p-2\), giving
\(d\le p^{p-2}-1\). When \(p=2\) the polynomial is a nonzero constant and
there is no support at all.
For \(p\le\log n/H\),
\[
 (p-2)\log p\le(\log n)(1-\log H/H)<\log n-\log Y
\]
eventually, because \(\log Y=3H\log H\).
Thus there is no such prime in any \(R_d\) with \(d\in B\), even before
conjugation stripping. It cannot divide \(U\).


The same argument controls simultaneous high-conductor orbits. For fixed
\(p\nmid n\) all actual singular orbits across \(B\) map, by the same
Frobenius power \(\zeta\mapsto\zeta^{p^e}\), to disjoint sets of roots of
that one degree-\((m-1)\) polynomial. Each orbit has degree at least
\(\log(n/Y)/\log p\). Thus the high block can contain at most
\(\lfloor(p-2)\log(p)/\log(n/Y)\rfloor\) singular Frobenius orbits at \(p\).
In particular for every fixed positive integer \(t\) it contains at most
\(t-1\) orbits simultaneously at every \(p\le t\log n/\log\log n\) with
\(p\nmid n\), for all sufficiently large \(n\).
At \(t=2\) this rules out **pairing between different high-conductor
orbits** in that growing prime range. It does not rule out repeated
depth, even residue degree, or absorption into the lower block at
such a prime, and gives no global upper bound on the remaining mass.

**Remaining obstruction.** This is a global mass reduction, not a proof
of nonsquareness. Repeated ideal depths, even residue-degree weights and odd-depth cancellations
entirely among high conductors can produce even rational exponents. A route to
closure would bound their combined prime-to-degree log mass below (1),
or independently force an odd total valuation. No such estimate is assumed
or proved. No fixed Target, Result, graph, workflow, verifier or selected route
changes. The analytic estimates, actual ideal index bridge and wild thresholds
are prose proofs/dependencies, not formal Lean claims.

## Replay

- `python3 Yamamura/Research/check_high_conductor_block.py`
  (Python 3.12.16 / SymPy 1.14.0). Exact totient-moment, cyclic-weight, modular
  resultant, HNF index and square-quotient controls. In the hard composite
  square `n=441,d=147`, the interior prime 281 supplies strictly positive
  weight missed by using only the two endpoints of the band.
- `lake exe cache get`; `python3 -m unittest discover -s tests`;
  `python3 scripts/verify.py` (Lean / Mathlib 4.36.0).
  The Lean module checks arithmetic ingredients: square quotient, finite
  moment bound and telescoping, geometric identity, fiber total and exact
  discrete periodic overlap mass, and the exact weighted even-budget identity.
  The first unformalized bridge is the power-basis modular rank argument
  for the actual cyclotomic multiplication map, then the local cap and
  quantitative prime sums.

## Lean verification status

`Yamamura.Research.HighConductorBlock` compiles under Lean 4.36 and is kernel-checked: gcd-quotient squareness `IsSquare (x/gcd x y)` from `IsSquare (x·y)` — the exact prime-to-degree surplus core, weighted moment-tail bounds, weighted geometric totient identity, and survival moments. Registered as graph node `high-conductor-block-input`. Wild conductor caps and analytic mass bridges remain unformalized.
