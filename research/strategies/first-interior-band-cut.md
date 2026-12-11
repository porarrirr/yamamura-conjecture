# First interior clipped harmonic bands, with a nonzero cofactor

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1),
[#619](https://github.com/porarrirr/yamamura-conjecture/pull/619),
[#620](https://github.com/porarrirr/yamamura-conjecture/pull/620),
[#554](https://github.com/porarrirr/yamamura-conjecture/pull/554),
[#557](https://github.com/porarrirr/yamamura-conjecture/pull/557).
Mathematical research in exploration; no endpoint, proof-graph, or workflow changes.

## Statement and scope

Let \(p>b\) be prime and work over any field of characteristic \(p\). Write \(b=tq+r\)
with \(0\le r<t\). The clipped harmonic rows are
\[
R_i(y)=\sum_{\substack{0\le j\\i+tj\le b}}\frac{y^j}{i+tj},
\qquad 1\le i\le t.
\]
For \(1\le q<t\) there is **no** common zero in each of the four unbounded shapes
\[
(t,r)=(2q-3,q-1),\quad (2q-5,q-1),\quad (2q-5,q-2),\quad(2q-5,q-3).
\]
These are the first two still-allowed \(q\)-lanes after the consecutive short- and
long-row exclusions of #619 and #620. The assertion concerns geometric
weights \(1,y,y^2,\ldots\), not the rank of the underlying Cauchy matrix.

For odd \(t\ge3\) it follows that any harmonic root \(x\) with \(x^t\) in the base field
and actual relative degree \(t\) must satisfy
\[
                         2b\ \ge\ t^2+8t-3 .
\]
The previous necessary bound was \(2b\ge t^2+4t+1\). This is a support exclusion only:
it does not show that any other prime has odd total discriminant valuation, and
does not control the fully split sector.

## 1. Higher cofactor, still a linear system

In each row block choose its largest summation index \(a\). Thus \(a=q\) in a long row
and \(a=q-1\) in a short row. Put
\[
D(X)=\prod_{j=0}^a(X+tj),\quad
V(X)=D(X)/X,\quad
W(X)=D(X)\sum_{j=0}^a\frac{y^j}{X+tj},\quad K=t(a+1).
\]
Use the long block for the first three shapes and the short block for the fourth.
All the denominators evaluated on the chosen block are between 1 and \(b\); no
denominator from the other block is evaluated. A common root makes \(W\) vanish
at the chosen consecutive row indices. Let \(P\) be the monic product of \(X-i\)
over those indices. Then \(W=P U\) with \(\deg U\le c\), where \(c=1,1,2,1\) in order.
The values \(W(0)=t^a a!\) and \(K\) are nonzero; only their prime factors matter,
even when the integer \(K\) is greater than \(p\).

A shift by \(t\) in the rational function sum cancels all interior poles, giving
\[
(X+K)P(X)U(X)-yX P(X+t)U(X+t)
     -(1-y^{a+1})X V(X)- K V(X)=0.
\]
Write \(U(X)=\sum_{g=0}^c u_g X^{c-g}\). Its coefficient equations are a
homogeneous linear system on the \(2c+4\) coordinates
\((u_g)_g,(-yu_g)_g,-(1-y^{a+1}),-K\) with the last coordinate nonzero.
The columns are \((X+K)P X^{c-g}\), \(X P(X+t)(X+t)^{c-g}\), \(X V\), \(V\).
In particular this does **not** assume that the first unknown coefficient of
\(U\) is nonzero, or replace a product of unknowns with unrelated variables in
the actual field solution. Loosening the unknowns can only create spurious
candidates, which must be checked.

For \(N=2c+4\), write \(z=1/X\) and multiply all columns by \(z^{a+1}\).
Use the coefficient rows with indices \(0,\ldots,N+1\) in \(z\); coefficients at
negative powers or beyond a polynomial's degree are zero. The checker uses
the five minors displayed in its source. Expansion by power sums and Newton's
identities determines the entries polynomially in \(q\), where \(t=2q-k\) and
\(r=q-d\) for the indicated \(k,d\). These polynomial entries specialize even
when a row index exceeds the degree: Newton's recurrence returns the
corresponding zero. Only the primes up to \(N+2\) can appear in the
denominators of the power sums and the Newton steps (successive power sums
can also be found by differencing the next integer power); the reconstruction
checks the denominator support explicitly. Here \(p>b\ge23\).

## 2. Exact prime-by-prime localization

Each minor is a stated product of small linear factors times a rational
polynomial. All of the factors divided out (\(q,q-1,\ldots,q-5,q+1,t\) when
present) are units in the relevant ranges. The exact checker divides these out
and verifies the product identity back in \(\mathbb Q[q]\), and verifies that
all scales needed to clear denominators are units at \(p>b\).

If the integer residual polynomials vanish at \(q\bmod p\), then \(p\)
divides the gcd of the four resultants with the first residual polynomial.
Over the resulting rough primes, take the gcd of **all five** normalized
polynomials over \(\mathbb F_p\), rather than treating a rational
polynomial gcd as evidence about characteristic \(p\). The exact outcomes:

| \(k,d\) | block | primes that may exceed the smallest \(b\) | common \(q\bmod p\) |
| --- | --- | --- | --- |
| \(3,1\) | long | \(103,131,1567\) | \(4\) |
| \(5,1\) | long | \(416881\) | \(4\) |
| \(5,2\) | long | \(67,28880069\) | \(6\) |
| \(5,3\) | short | \(61,137\) | \(5\) |

Since \(0<q<p\) and \(q>k\), the only remaining pairs \((t,b)\) are \((5,23)\)
and \((7,46)\). These are **spurious linear-system candidates**, not
harmonic roots. Compute the exact gcd of pairwise resultants of the
denominator-cleared first row with the other rows. For both pairs it is
positive and all its prime factors are at most \(b\), ruling out \(p>b\).
The same direct arithmetic is used below for other small lengths.

## 3. Transfer and improved odd-length bound

If \(x\) has degree \(t\) over the base field and \(y=x^t\) lies in it, the
expansion of \(H_b(x)=\sum_{i=1}^b x^i/i\) in the basis \(x,\ldots,x^t\)
has coefficients \(R_i(y)\). This is a basis because \(x\ne0\) and it is
obtained from \(1,x,\ldots,x^{t-1}\) by multiplication by \(x\). So a harmonic
root would make all rows vanish.

For \(q<t\), the previous necessary interval is \(t-q+2\le r<q\), except
for the raw row exception \(t=3,b=10,p=11,y=1\) in #620. That exception has
degree at most two since \(X^3-1=(X-1)(X^2+X+1)\), so it cannot be an actual
relative-degree-three harmonic root. When \(q=0\) no basis coefficient at
a nonzero term can vanish. Otherwise the interval gives \(2q\ge t+3\),
with parity forcing the first two lanes \(2q=t+3,t+5\) before
\(2q\ge t+7\). Those two lanes have exactly the four shapes above.
Consequently
\[
  2b\ge 2tq+2(t-q+2)=(t-1)2q+2t+4\ge t^2+8t-3.
\]
For \(q\ge t\) and \(t\ge9\), \(b\ge t^2\) already implies the inequality.
For \(t=3,5,7\) the prior bound and \(q\ge t\) leave only
\(t=3,b=11,\ldots,14\);
\(t=5,b=25,\ldots,30\); and \(t=7,b=49,50\).
The endpoint \(b=t^2\) is excluded in general by the \(t\) distinct
short-row zeros of a nonzero numerator of degree at most \(t-1\).
All other entries are verified by the same exact, all-characteristic
pairwise-resultant gcd procedure. No untested prime remains in these cases.

## 4. Exact controls and verification

All four shapes occur as actual strict-Q3 leading digits at \(p=11939\),
depth \(3\), relative length \(127\), with split base. In order of increasing
leading digit the pair \((b,s)\), where the degree is \(n=s^2\), is
\((8319,118983887),(8445,119881523),(8446,119888635),(8447,119895747)\).
Each \(s\) is divisible by \(127\) exactly once, and
\(\operatorname{ord}_{127^2}(11939)=127\) while
\(\operatorname{ord}_{127}(11939)=1\). A primitive conductor-\(127^2\) root
\(x\) therefore has relative degree 127 and \(x^{127}\) has order 127 in the
prime field. Each of the four first-row polynomials has gcd one with
\(\Phi_{127}\) over the prime field, independently checking support absence
in this conductor. These controls do not evaluate the full discriminant.

Lean checks the nonzero-coordinate matrix implication, lane arithmetic,
postponed and high-lane bounds, and the geometric/conductor parameters
of the four controls. The moment determinants, finite-field gcds and
resultants are exact external computations. The rational-function
calculation, link from its coefficient identities to those computations,
and transfer to harmonic roots are written mathematics, not Lean
declarations. Python 3.12.16/SymPy 1.14 exact replay: 7.10 s, 59,140 KiB peak RSS.
Lean and Mathlib 4.36 ordinary verifier passed 4,204 jobs and both kernel replays;
8 tests passed, with 5 direct and 3,521 transitive research imports. Replay:
```sh
python3 Yamamura/Research/check_first_interior_band_cut.py
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

**Next residual obligation:** the next \(q\)-lane admits cofactor degree
three in the middle and grows thereafter. A further bound on nonsplit
support cannot substitute for a degree-adaptive witness or global
noncancellation argument. No full-squareclass claim follows here.

## Lean verification status

`Yamamura.Research.FirstInteriorBandCut` compiles under Lean 4.36 and is kernel-checked: the matrix implication for nonzero coordinates, interior-lane arithmetic, the necessary digit bound `2b≥t²+8t−3`, and control parameters behind the first two interior quotient lane exclusions. Registered as graph node `first-interior-band-cut-input`. The moment/resultant identities and harmonic-root transfer remain unformalized.
