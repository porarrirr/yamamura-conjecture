# Odd-square second-band existence: exact scope and an independent control

Mathematical audit on the unresolved `target`, related to #141 and #178.
This note does not claim new nonsquare-degree coverage or a proof of the
odd-square conjecture. It distinguishes a failed use of an available bound
from a theorem that an entire analytic approach is impossible.

## 1. The exact local formula does not supply a prime

Let

\[
F_n(X)=1+\sum_{k=1}^n\frac{X^k}{k},\qquad
G_n(X)=\frac{X^n-1}{X-1},\qquad
R_n=\frac{2^n+1}{3}.
\]

Take an odd square \(n\ge9\) and a prime \(n/3<p<n/2\).
Such a prime has \(p\ge5\), \(p^2>n\), and \(p\nmid n\).
Over the localization at \(p\), \(pF_n\) is integral, and

\[
pF_n(X)\equiv X^p+\tfrac12X^{2p}\pmod p.
\]

Since Frobenius permutes the nonidentity \(n\)-th roots of unity,
their product is 1, and \(n\) is odd,

\[
\begin{aligned}
\operatorname{Res}(G_n,pF_n)
&\equiv\prod_{\zeta^n=1,\,\zeta\ne1}
   \zeta^p(1+\zeta^p/2)\\
&=2^{-(n-1)}\prod_{\zeta^n=1,\,\zeta\ne1}(2+\zeta)\\
&=2^{-(n-1)}R_n\pmod p.
\end{aligned}
\]

If \(p\nmid R_n\), then
\(v_p(\operatorname{Disc}(F_n))=-(n-1)\), which is even.
Its unit has quadratic character \((R_n/p)\): the discriminant sign is
+1, \(n\) is a square, and \(2^{n-1}\) is a square. Consequently a prime
in this specific interval with \((R_n/p)=-1\) proves nonsquareness.
If \(p\mid R_n\), the displayed congruence alone gives neither the
valuation parity nor the next unit digit.

For odd \(n\ge3\), the elementary congruence \(R_n\equiv3\pmod8\)
proves that \(R_n\) is nonsquare. It does not place a nonresidue prime,
or a divisor of \(R_n\), in the required interval.

## 2. What the quantitative GRH discussion establishes

The comparison source is the immutable
[PR #178 research note, section 3](https://github.com/porarrirr/yamamura-conjecture/blob/8dd5380f8b4faa18c53fd83826984ce7b4570a18/research/strategies/effective-grh-nonsquare-complete.md).
Its line 52 says that the squarefree kernel \(D_2=\operatorname{sf}(R_n)\)
"typically has" \(\log D_2\asymp n\). The qualifier makes this a
heuristic description; the note supplies no proof of that asymptotic.
The PR description's corresponding bullet omits the qualifier. This
audit does not claim that the asymptotic is false.

Write \(R_n=D_n u_n^2\) with \(D_n\) positive and squarefree.
The exact implications available without an additional estimate are

\[
1<D_n\le R_n,\qquad D_n\equiv3\pmod8,\qquad
\Delta_{\mathbb Q(\sqrt{D_n})}=4D_n,
\]

and therefore

\[
\log\Delta_{\mathbb Q(\sqrt{D_n})}
\le \log(4R_n)=n\log2+O(1).
\]

The equality \(\log R_n=n\log2+O(1)\) does not by itself provide a
matching lower bound on \(\log D_n\), since the square factor \(u_n^2\)
has been removed.

Under GRH, [Grenie--Molteni, Corollary 1.2, equation (1.5)](https://arxiv.org/html/1312.4463v4)
gives, for \(x\ge100\),

\[
|\psi_K(x)-x|\le\sqrt{x}
\left[\left(\frac{\log x}{2\pi}+2\right)\log\Delta_K
+\left(\frac{\log^2x}{8\pi}+2\right)[K:\mathbb Q]\right].
\]

At the two endpoints \(x=n/2,n/3\), substituting the elementary upper
bound \(\log\Delta_K\le n\log2+O(1)\) yields a positive error
majorant of order \(n^{3/2}\log n\). That substituted majorant eventually
exceeds the interval's main term \(n/6\), so this particular sufficient
inequality cannot guarantee an inert prime uniformly.

This statement is about an **upper bound used in the argument**. It is
not a lower bound for the actual Chebyshev error, a proof that the actual
\(D_n\) is exponentially large, or a proof that every GRH-based or
arithmetic method must fail. A smaller upper bound for the actual
\(D_n\), or an estimate using additional structure of this family, could
change the comparison. Conversely, even an exponential lower bound for
\(D_n\) would only show that this generic estimate is insufficient;
it would not rule out finer information on these characters.

For example, under GRH, the hypothetical additional bound
\(\log\Delta_K=o(\sqrt n/\log n)\) along a sequence would make the
displayed endpoint errors \(o(n)\). The ordinary prime-power correction
is \(O(\sqrt n\log n)\), and ramified prime mass is at most
\(\log D_n\), also \(o(n)\). The usual comparison would then force an
inert prime in \((n/3,n/2)\) for sufficiently large members of that
sequence. No such bound for the present \(D_n\) is proved here.

## 3. An exact actual-polynomial control at n = 49

This known strict-third-quarter degree illustrates the location issue:

\[
R_{49}=187649984473771=43\cdot4363953127297.
\]

Both factors are prime and both exceed \(49/2\). Thus the nonsquare
integer \(R_{49}\) has no prime divisor at all in its second band.
In particular, its factor 43 does not supply an odd valuation of the
actual critical product: that product is nonzero modulo 43.

Let \(L=\operatorname{lcm}(1,\ldots,49)\), \(A=LF_{49}\), and
\(W=\operatorname{Res}(G_{49},A)\). Exact modular calculations give:

| p | W modulo p | Quadratic character |
| --- | ---: | ---: |
| 3 | 1 | +1 |
| 5 | 1 | +1 |
| 7 | 1 | +1 |
| 11 | 5 | +1 |
| 13 | 1 | +1 |
| 17 | 1 | +1 |
| 19 | 3 | -1 |

All displayed valuations of \(W\) are zero. The prime 19 lies in the
second band and detects a nonsquare **unit**, not a divisor of \(R_{49}\):
\(R_{49}\equiv14\pmod{19}\). Directly,
\(v_{19}(\operatorname{Disc}(F_{49}))=-48\), and
\(19^{48}\operatorname{Disc}(F_{49})\equiv14\pmod{19}\).

Replay:

```sh
python3 Yamamura/Research/check_second_band_obstruction.py
```

The checker uses standard-library integer arithmetic, trial division to
certify both displayed prime factors, a Euclidean modular resultant,
and an independent full Sylvester determinant at 19 and 43. It derives
the scaling back to the original rational discriminant. The replay
passed with Python 3.12.16 in 0.069 seconds and 9,600 KiB peak RSS in
the current environment. No Lean theorem is claimed for this checker.
This is a
finite exact control and a clarification of a proof obligation, not
new degree coverage. The unresolved requirement remains existence of a
successful actual-polynomial obstruction for every prescribed odd square.
