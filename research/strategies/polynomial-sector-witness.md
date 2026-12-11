# Polynomial-scale surviving primes in septimal Q3 blocks

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7586966535)),
#202, #565, #569, #572 and #576. Mathematical research, outside the selected
route. Unlike the small-prime exclusion in #576, this proves existence of
a large prime of **odd full-discriminant valuation**, not necessarily above
the degree.

## Statement

Fix \(t\ge0\), put \(A=7^{2t}\), \(X=2^k\), \(Y=\sqrt{X/A}\) and
\(\delta=\sqrt{7/4}-\sqrt{3/2}\). Call a Q3 block aligned if
\(2<X/7^e<16/7\) for an integer \(e\ge1\), so the entire block is in
septimal Band 3. The aligned indices \(k\) have density \(\log_7(8/7)>0\).
In every sufficiently large aligned block:

* At least 15% of the prime roots \(q\) with
  \(\sqrt{3/2}\,Y<q<\sqrt{7/4}\,Y\) have a prime
  \(p>Y^{1/3}=(X/A)^{1/6}\) of odd discriminant valuation at \(n=Aq^2\).
* At least 4% of these roots have such a prime \(p>q^{1/3}\).
  For \(t=0\) this is \(p>n^{1/6}\).

Additionally, with the band-adaptive refinement below, at least 49% of
prime roots for each fixed pattern have a witness beyond \( (3X/2)^{1/6} \),
and at least 30% for \(A=1\) beyond \((3X/2)^{1/5}\).

In all conclusions \(p\ne q,7\), \((p/7)=-1\), and
\(\operatorname{ord}_{q^2}(p)\) is odd. These are unconditional lower
bounds, not an effective threshold or a bound in unaligned blocks.

## Exact projected sign and no cancellation

Write \(S_m=1+Z+\cdots+Z^{m-1}\), \(L=\operatorname{lcm}(1,\ldots,n)\) and
\(R_d=\operatorname{Res}(\Phi_d,LF_n)\). From \(F_n'=S_n\) and the
odd-square identity \(n\equiv1\bmod 8\), one has exactly
\[
 \operatorname{disc}(F_n)=\frac{n}{L^{n-1}}\prod_{d\mid n,\ d>1}R_d .
\]
The prefactor is a rational square. Each \(R_d\) is positive by the
complex-conjugate pairs and the known irreducibility of \(F_n\) (see
[Cullinan and Gajek-Leonard](https://math.colgate.edu/~integers/z39/z39.pdf)).
For \(q\ne7\), retain
\(T=R_qR_{q^2}=\operatorname{Res}(S_{q^2},LF_n)\).
For \(p\ne7\) with \((p/7)=-1\), every omitted conductor \(d\) is
divisible by \(7\). In \(\mathbb Q(\zeta_d)\) the residue degree of
every prime over \(p\) is even: the field contains \(\mathbb Q(\zeta_7)\),
where the residue degree is the order of \(p\) modulo 7, necessarily
even for a nonresidue. Residue degrees in a tower multiply; ramification
in other layers does not alter this. Thus \(v_p(T)\equiv
v_p(\operatorname{disc} F_n)\pmod 2\) in this sector.

For an aligned block \(7^e F_n\bmod 7\) is \(H_3(Z^{7^e})\),
where \(H_3(Z)=Z+4Z^2+5Z^3=5ZK(Z)\) and \(K(Z)=Z^2-2Z+3\).
The exponent \(7^e\) permutes the nonidentity \(q^2\)-th roots, whose
product is one. If \(q^2\equiv25\bmod48\), then
\[
 \operatorname{Res}(S_{q^2},7^e F_n)\equiv
 \operatorname{Res}(S_{q^2},K)\equiv3\bmod 7.
\]
Indeed \(K\) is irreducible modulo 7 (discriminant 6), and for a
root \(\alpha\) the identities \(\alpha^{24}=-1,\alpha^{48}=1\)
follow by squaring \(\alpha^2=2\alpha-3\). The geometric series at
\(\alpha\) is \(-(\alpha+1)/(\alpha-1)\), with norm
\(K(-1)/K(1)=6/2=3\) modulo 7. The scalar \(5^{q^2-1}\) is one and
switching resultant order has even sign. Passing to \(L\) multiplies
by a 7-unit to the even power \(q^2-1\). So \(T\) is a 7-unit with
\((T/7)=-1\), and at least one prime in the sector has odd valuation.

One can remove the possibility \(p=q\) without imposing a class modulo
7 on \(q\). For fixed \(A\), eventually \(q>A\) and \(q\) does not divide
the numerator of the nonzero rational \(H_A(1)=\sum_{j=1}^A 1/j\).
Then \(\lfloor\log_q n\rfloor=2\) and \(q^2F_n\bmod q\) is
\(\sum_{j=1}^A Z^{jq^2}/j\). In characteristic \(q\),
\(S_{q^2}=(Z-1)^{q^2-1}\), so this normalized resultant is a unit by
evaluation at one. In particular \(v_q(T)=0\) (also with \(L\)).
For any remaining odd \(T\)-valuation, some \(R_{q^j}\) has odd
valuation. Its residue degree \(\operatorname{ord}_{q^j}(p)\) is odd.
The order in passing from \(q\) to \(q^2\) changes by a factor dividing
\(q\), so \(\operatorname{ord}_{q^2}(p)\) is odd.

## Primitive, odd-degree budget

Let \(B<q\) with \(B\le n\). If \(p\le B\) is in the sector and has
odd \(T\)-valuation, choose a layer \(q^j\) of odd valuation. Some
primitive \(q^j\)-th root in the residue field zeros the normalized
polynomial. For \(u=\lfloor\log_p n\rfloor\) and
\(b=\lfloor n/p^u\rfloor\le p-1\), its reduction is
\(H_b(Z^{p^u})\) with \(H_b(Z)=\sum_{i=1}^b Z^i/i\).
Frobenius permutes the primitive roots. As they are nonzero, their
minimal polynomial of degree \(d=\operatorname{ord}_{q^j}(p)\)
divides \(H_b(Z)/Z\); hence \(d\le p-2\). This applies at any odd
valuation depth.

Now \(h=\operatorname{ord}_q(p)\) divides \(d\) and is odd with
\(1\le h\le p-2<q\). Over \(\mathbb F_q\), \(p\bmod q\) has exact
order \(h\), so \(\Phi_h(p)\equiv0\bmod q\). Unlike charging \(q\) to
\(p^d-1\), this charges only a primitive factor. Every exceptional
root \(q\) divides the same positive integer
\[
 U(B)=\prod_{\substack{p\le B\,\mathrm{prime}\\(p/7)=-1}}
       \prod_{\substack{1\le h\le p-2\\h\ \mathrm{odd}}}\Phi_h(p).
\]
The sum of \(\log q\) over distinct exceptional roots is at most
\(\log U(B)\), independently of \(A\). This does not assume
independence of collisions or of their valuations.

The bounds are
\[
 \log\Phi_h(p)\le\varphi(h)\log(p+1),\qquad
 \sum_{\substack{h\le z\\h\text{ odd}}}\varphi(h)
   =2z^2/\pi^2+O(z\log(2z)).
\]
The first bounds each complex factor. For the second,
\(\varphi(h)=\sum_{a\mid h}\mu(a)h/a\); the odd multiples contribute
\(\sum_{b\le z/a,\ b\text{ odd}}b=(z/a)^2/4+O(z/a+1)\), with main
coefficient \(\tfrac14\prod_{\ell\ \mathrm{odd\ prime}}(1-\ell^{-2})
=2/\pi^2\). Replacing \(\log(p+1)\) by \(\log p\) costs \(O(B^2)\);
the totient error is \(O(B^2\log^2 B)\) even allowing all integers \(p\).
By partial summation and the prime number theorem in fixed
progressions modulo 7,
\(\sum_{p\le B,(p/7)=-1}p^2\log p\sim B^3/6\). Hence
\(\log U(B)\le (1/(3\pi^2)+o(1))B^3\).

## Counting and density

Full prime-root mass is \((\delta+o(1))Y\); exactly half the reduced
classes modulo 48 have square 25, so these roots have mass
\((\delta/2+o(1))Y\) by the prime number theorem in fixed progressions
(see [Davenport](https://w3.impa.br/~goncalves/NotesDavenport.pdf#page=39)).
Deleting the fixed finite exclusions for \(A\) has no asymptotic cost.
At \(B=Y^{1/3}\) the surviving fraction is at least
\(\tfrac12-1/(3\pi^2\delta)-o(1)>0.15\); at
\(B=(\sqrt{7/4}\,Y)^{1/3}\), every \(q^{1/3}<B\), and the lower bound is
\(\tfrac12-\sqrt{7/4}/(3\pi^2\delta)-o(1)>0.04\).
The weighted estimates are also counting estimates since
\(\log q=\log Y+O(1)\). Strict endpoints cost at most two terms.

Since \(k\log_7 2\) is an irrational rotation, the fractional parts in
\((\log_7 2,\log_7(16/7))\) have density \(\log_7(8/7)\).
These are entire **aligned** blocks; the required sign is not
guaranteed in other blocks, consistent with #573. The results give
no assertion on the unselected roots or arbitrary composite roots.
The next scale needs more than the [raw primitive budget](../failures/polynomial-primitive-budget-next-shell.md).

## Band-adaptive improvement to exponent \(1/5\)

The global budget above charges orders up to \(p-2\) even when the
actual leading digit is much smaller. Retaining the leading-digit
bound allows a larger cutoff without increasing the order of the
exceptional mass.

Write \(\alpha=3/2,\ \beta=7/4\) and \(B_j=(\alpha X)^{1/j}\). For
each prime in the sector use the largest possible order bound
from \(b-1\) for \(n\) in the block (or an upper bound on it), and
charge only odd indices up to that bound. This is a *single* finite
primitive-value product for all roots in the block, not one product
per degree. As before, the thresholds are \(o(q)\) for each fixed \(A\).

First set \(C=(\beta X)^{1/7}\). Primes \(p\le C\) cost \(O(C^3)\).
For \(C<p\le B_6\) one has \(p^6<n<p^7\), so \(b\le\beta X/p^6\).
Bounding the totient sum by \(O(b^2)\) and summing the weighted prime
tail gives a cost \(O(X^2 C^{-11})=O(X^{3/7})\). Thus for every fixed
\(t\), the exceptional mass through \(B_6\) is \(o(Y)\). In particular
**at least 49%** of the prime roots in each sufficiently large aligned
block have a surviving prime \(p>(3X/2)^{1/6}\); the liminf bound
from this argument is \(1/2\).

To go up to \(B_5\), add the primes in \(B_6<p\le B_5\).
Here \(p^5<n\), hence \(u\ge5\) and \(b\le\beta X/p^5\).
The odd totient asymptotic bounds the main additional cost by
\[
 \frac{2\beta^2 X^2}{\pi^2}
  \sum_{\substack{p>B_6\\(p/7)=-1}}\frac{\log(p+1)}{p^{10}}
 =\left(\frac{\beta^2}{9\pi^2\alpha^{3/2}}+o(1)\right)\sqrt X.
\]
The tail asymptotic is \(B_6^{-9}/18\), by the fixed-progressions PNT
and partial summation. Extending the main sum to infinity is an upper
bound, not an assumption on the bands beyond \(B_5\).
The totient error costs \(O(X\log X\sum_{p>B_6}\log(p+1)p^{-5})
=O(X^{1/3}\log X)\). Consequently when \(A=1\), the fraction with a
surviving prime \(p>B_5\) is at least
\[
 \frac12-\frac{\beta^2}{9\pi^2\alpha^{3/2}\delta}-o(1)>0.30 .
\]
In particular **at least 30%** of prime-square degrees in every
sufficiently large aligned block have an odd-valuation prime
\(p>(3X/2)^{1/5}>(6n/7)^{1/5}\).
At \(A>1\) the \(B_5\) cost must be divided by root mass of order
\(\sqrt{X/A}\); no \(1/5\) conclusion is claimed there.

## Reproduction and limits

- Lean 4.36.0: run lake env lean Yamamura/Research/PolynomialSectorWitness.lean.
  The module checks primitive value capture, odd-sector budget membership,
  sign-to-odd-row transfer, the residue-class count, the exact Band-3
  geometric pair, and the strict numerical margins. The number-field, analytic and rotation arguments
  above are not Lean declarations.
- Native exact checks: run python3 Yamamura/Research/check_polynomial_sector_witness.py
  for the residue table, direct coefficient-fold comparisons, actual
  prime-square patterns and primitive-product controls. They do not
  check an effective asymptotic threshold.

- Environment: Lean/Mathlib v4.36.0, 8 repository tests, ordinary
  verification PASS (6,076 jobs; research and target kernel replays
  and import/axiom audit; 10 direct and 4,748 transitive imports).
  CPython 3.12.16, python-flint 0.9.0, SymPy 1.14.0: 15 aligned
  cases with 15 lower exclusions, 6 independent direct folds and
  39 primitive-order controls in 0.16 s (peak 59,440 KiB).
  A separate exact resultant at degree 25 has negative sector sign
  and no odd sector valuation at any prime up through 50,000.

## Lean verification status

`Yamamura.Research.PolynomialSectorWitness` compiles under Lean 4.36 and is kernel-checked: primitive-factor capture at a collision, the exact paired Band-3 geometric residue, the abstract sign/parity transfer forcing a large odd prime, and the numerical margins. Registered as graph node `polynomial-sector-witness-input`. Number-field and prime-counting arguments remain unformalized.
