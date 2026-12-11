# Moving-prime full-rank exclusion by reflected harmonic prefixes

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1), [scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7605114730), [#554](https://github.com/porarrirr/yamamura-conjecture/pull/554), [#619](https://github.com/porarrirr/yamamura-conjecture/pull/619), [#622](https://github.com/porarrirr/yamamura-conjecture/pull/622), and [#623](https://github.com/porarrirr/yamamura-conjecture/pull/623). Mathematical research; target/exploration. Fixed endpoint, route, graph, tools and workflows unchanged.

## Exact statement

Let \(1\le q<t\), \(1\le r<t\), and \(b=tq+r\). For a prime in the moving window
\[
                   b<p\le tq+2(t-q)-3,
\]
the \(t\)-by-\((q+1)\) clipped harmonic matrix over **any** characteristic-\(p\) field has full column rank. Its \(i\)-th row acts by
\[
  \sum_{j=0}^{q-1}\frac{w_j}{i+tj}
        +[i\le r]\frac{w_q}{i+tq}.
\]
The masked term is not evaluated in a short row. There is no bound on \(t,q,r\) or on the offset \(2q-t\). The nontrivial part treats arbitrary geometric **and nongeometric** weights. For \(r=0\) the extra column vanishes, so full rank is false as stated; a geometric vector is still excluded by the short rows.

At each of the **next two layers**, \(p=tq+2(t-q)-2\) or \(p=tq+2(t-q)-1\) (still \(p>b\)), every nonzero kernel has \(\sum_{j=0}^{q-1}w_j\ne0\). In particular a geometric vector with \(y\ne1\) and \(y^q=1\) is still excluded. This is a restricted-kernel statement, not a full-rank claim at these two layers.

Consequently, \(H_b(X)=\sum_{i=1}^b X^i/i\) has no root \(x\) of relative degree \(t\) over a characteristic-\(p\) base containing \(x^t\) in this window. For \(x\ne0\), the \(x,\ldots,x^t\) coordinates of \(H_b(x)\) are exactly these rows at \(w_j=(x^t)^j\). For the actual normalized below-degree values, let \(e\) be the largest integer with \(p^e\le n\) and \(b=\lfloor n/p^e\rfloor\). Only \(k=p^e i\) survives in \(p^eF_n(x)\) mod \(p\), giving exactly \(H_b(\bar x^{p^e})\). On a conductor prime to \(p\), the Frobenius power preserves relative degree and torsion order. The exclusion therefore makes the corresponding \(p^eF_n(x)\) a local unit. This excludes possible leading-band **support**, not full discriminant cancellation. The prime window is about the **leading digit** \(b\), not necessarily a prime above the degree \(n\) of the full logarithmic polynomial.

## 1. Interpolation and reflection

Write \(K=tq\), \(p=K+c\), \(g=t-q\), \(a=c-r\), \(u=c-1\), and
\[
 D(X)=\prod_{j=0}^{q-1}(X+tj),\qquad S(X)=\prod_{i=r+1}^{t}(X-i).
\]
As in #622, a nontrivial kernel must have \(w_q\ne0\). Otherwise the numerator of the shared short sum has degree at most \(q-1<t\) and vanishes at all \(t\) rows, so all pole residues are zero. Scale to \(w_q=-1\). The short numerator vanishes at \(r+1,\ldots,t\) and has the form \(S V\), \(\deg V\le h=q-1-(t-r)=r-g-1\). On the long rows it satisfies
\[
              V(i)=\frac{D(i)}{(i+K) S(i)}\ne0,\qquad 1\le i\le r.  \tag{1}
\]
If \(h<0\) this already contradicts a nonzero solution. Likewise \(r>q\) is impossible from the long numerator of degree at most \(q\). Hence we may assume \(g+1\le r\le q\). In particular \(q\ge g+1\), \(p>2t\), and \(c\le2g-3\le t-4\).

For each \(i\) with \(a\le i\le r\), the partner \(j=c-i\) is also in that interval. Reflection of the actual pole products gives
\[
   D(j)=(-1)^q D(i)\frac{i+K}{i},\qquad j+K=-i.
\]
Thus with \(L_i=S(i)/i^2\), (1) becomes \(V(j)L_j=(-1)^{q+1}V(i)L_i\). Also
\[
          \frac{L_{i+1}}{L_i}=\frac{r-i}{t-i}\frac{i^2}{(i+1)^2}
                      \qquad(1\le i<r).
\]
For \(a\le i<r\), multiply the two reflected weight ratios at \(i\) and \(u-i\); the sign cancels. With \(z=X(u-X)\), \(A=t(t-u)\), \(B=r(a-1)\), the resulting condition is
\[
 (z-B)z^2 V(X+1)V(c-X)
       =(z+A)(z+c)^2 V(X)V(u-X)                    \tag{2}
\]
at every \(X=i\) in that range. All denominators before clearing are units as \(p>b\).

Both products in \(V\) are polynomials of degree at most \(h\) in \(z\) with the same highest coefficient when they are expressed at their actual degree. To see this, the paired arguments have sums \(u+2\) and \(u\), and products \(z+c\) and \(z\); symmetry and the leading monomial of \(V\) give the identical highest coefficient \(\operatorname{lc}(V)^2\). More explicitly, the mixed terms of degrees \(j>k\) are \((AB)^k(A^{j-k}+B^{j-k})\) in the two arguments \(A,B\). At a constant sum, that term has degree at most \(\lfloor (j+k)/2\rfloor\) in their product, less than \(\deg V\) unless both powers are the top power. The cubic terms of (2) therefore cancel, so the difference has degree at most \(h+2\) in \(z\).

Two sample indices give the same \(z\) only when they are equal or sum to \(u\), since
\[
 z_i-z_j=(i-j)(u-i-j),\qquad |i-j|,\ |u-i-j|<p.
\]
There are exactly \(\lceil(r-a)/2\rceil\) distinct samples. And \(r-a=2r-c\ge 2h+5\) follows from \(c\le2g-3\). So there are at least \(h+3\) distinct roots, and (2) holds as a polynomial identity.

## 2. The explicit periodic obstruction

Set \(W(X)=V(X)/V(c-X)\). The identity (2) implies, as nonzero rational functions,
\[
 \frac{W(X+1)}{W(X)}=F(X)F(u-X),\qquad
 F(X)=\frac{(X+1)^2(X+t-u)}{X^2(X-a+1)}.         \tag{3}
\]
Construct a comparison numerator and reflection by
\[
 P_*(X)=X^3\prod_{j=u-t+1}^{-1}(X-j)\prod_{j=1}^{a-1}(X-j),
 \qquad Q_*(X)=P_*(c-X).
\]
The second product is empty when \(a=1\). The factors telescope directly:
\(P_*(X+1)/P_*(X)=F(X)\). Hence \(W_*:=P_*/Q_*\) satisfies (3) and \(W/W_*\) is invariant under unit translation.

The roots of \(P_*\) are at most \(a-1\); those of \(Q_*\) are at least \(r+1\). They are disjoint mod \(p\) as their total integer span is less than \(2t<p\). In particular \(P_*,Q_*\) are coprime and \(\deg P_*=\deg Q_*=t-r+2\). Also neither \(V\) nor \(V(c-X)\) vanishes at \(X=a\), by (1), and neither comparison factor vanishes there.

The numerator and denominator of \(W/W_*\) both have degree at most \(h+(t-r+2)=q+1<p\); this remains true in reduced form. A reduced rational fraction \(P/Q\) of these degrees with period 1 is constant: start where \(Q(a)\ne0\), use \(P(X+1)Q(X)=P(X)Q(X+1)\) and coprimality to show all \(p\) successive denominators stay nonzero with equal values, and apply the degree bound to \(P-(P(a)/Q(a))Q\). This elementary characteristic-\(p\) step is checked in Lean.

Thus \(W\) is a nonzero constant times \(P_*/Q_*\). Coprimality forces \(P_*\mid V\), while
\(t-r+2>h\): to check the latter, \(h\ge 2r-t-1\) from \(r\le q\), and \(2h+5\le 2r-c<r\) from \(r<c\). This contradicts the degree bound for \(V\). It proves the full-rank claim without fixing \(2q-t\), doing polynomial resultant arithmetic at recurring offsets, or assuming geometricality.

## 3. Trading degree drops for two more prime layers

The periodic obstruction applies unchanged with an upper bound \(d\) on \(\deg V\) in place of \(h\), provided
\[
 c\le t-1,\quad 2r-c\ge2d+5,\quad d<t-r+2
\]
(and the same nontrivial interpolation hypotheses). Pairing now gives degree at most \(d+2\). The comparison quotient still has numerator and denominator degree at most \(h+(t-r+2)<p\), so the proof is identical. A negative upper bound just means the nonzero \(V\) does not exist.

For \(c=2g-2\) or \(2g-1\), at a nontrivial \(r\) we have \(r<c\le2g-1\), \(c\le t-2\), \(h\le g-3\), and \(t-r\ge g\). There are exactly \(h+2\) distinct paired sample points. If the leading coefficient of the short numerator vanished, then \(\deg V\le h-1\) and the strengthened inequalities hold with \(d=h-1\). Thus its leading coefficient \(\sum_{j=0}^{q-1}w_j\) cannot vanish. For geometric weights and \(y^q=1\ne y\), it does vanish, proving the two-layer assertion. The next coefficient for such weights is nonzero: it equals \(-t\sum_{j=0}^{q-1}j y^j=-tq/(y-1)\). So torsion itself gives exactly one degree drop, not two.

## 4. Controls and proof boundary

The replay scans the nontrivial shapes through \(t=250\): 59,658 prime windows and 1,220,815 clipped shapes, including 62 that need a higher moment. It computes exact modular rank certificates (the forward moment of order zero suffices unless it vanishes), separate direct congruences for \(D\) and \(S\), and exact polynomial telescoping and coprimality identities in integer polynomial arithmetic. Zero first moments in the scan are **not** evidence of rank defect; a higher prefix moment is tested whenever needed. The two further layers are checked separately (2,616 prime windows and 71,682 shapes; no ordinary rank defect in this finite scan). If the first \(g\) prefix moments vanish there, the next moment would have to be nonzero to exclude the kernel with one degree drop.

Six actual strict-Q3 anchors have odd nonsplit base degrees 3, 21, 63 or 65 and relative lengths 127 or 131. They are beyond the fixed-offset integration of #622 and its O=23 checkpoint, and \(p-b\) ranges from 1 to 21. For example \(s=90510239319647\), \(n=s^2\), \(p=9721\), depth 6 and \(K_{\rm dyadic}=92\) give \((t,q,r)=(127,76,56)\), with moving gap \(p-b=13\); the orders of \(p\) modulo 127 and \(127^2\) are 63 and \(63\cdot127\), respectively. A separate dense modular gcd \(\gcd(H_b,\Phi_{t^2})=1\) and a full matrix rank computation independently check every anchor. These are leading-band checks, not whole discriminant witnesses.

For the strengthened torsion cut, \(s=1393919523\), \(n=s^2\), \((t,q,r)=(243,153,91)\), \(p=37357\), depth 3 and dyadic block 60 give \(p-tq=178=2(t-q)-2\). Here \(p\) has order 243 modulo 729 and order 1 modulo 3. A primitive conductor-729 root \(x\) has \(y=x^{243}\) of order 3, dividing 153. Thus the extra-layer conclusion applies to this actual leading band, with independent \(\gcd(H_b,\Phi_{729})=1\); \(p-b=87\).

An unrestricted kernel at \(c=2g-2\) would not yet contradict the sample count: a nonzero difference polynomial of degree \(h+2\) could vanish at all \(h+2\) sampled points. The two-layer claim imposes a degree drop and does not extend full rank to all weights there. The #622 square-matrix rank defect remains.

Replay \(\texttt{python3 Yamamura/Research/check_reflected_harmonic_prefix.py}\), \(\texttt{lake exe cache get}\), \(\texttt{python3 -m unittest discover -s tests}\), and \(\texttt{python3 scripts/verify.py}\). Lean checks the small-degree periodic rational obstruction, numerator divisibility/degree comparison, paired-factor algebra, sample inequality, and two exact strict-Q3 controls. The full harmonic interpolation/reflection and cyclotomic transfer remain written mathematics with exact executable control calculations. Exact Python 3.12.16/python-flint 0.9.0 replay: 42.60 s, 30,608 KiB; Lean/Mathlib 4.36 ordinary verifier: 4,196 jobs, both kernel replays and eight unit tests.

**First residual goal:** force the degree drop in actual remaining probes, or handle the saturated case at \(c=2(t-q)-2\) directly. A useful global advance would be a prime choice delivering a surviving nonsquare witness rather than only removing a possible cancellation source. Fully split and general far-prime sectors remain open.

## Lean verification status

`Yamamura.Research.ReflectedHarmonicPrefix` compiles under Lean 4.36 and is kernel-checked: the low-degree rational periodicity obstruction, reduced numerator degree implication, reflection pair algebra, extra-layer arithmetic, and control data behind the moving-window leading-band full-rank exclusion. Registered as graph node `reflected-harmonic-prefix-input`. The full interpolation and cyclotomic transfer remain unformalized.
