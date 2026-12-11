# Reciprocal compression of complete stationary fibres

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1)
([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7633869379)),
[#625](https://github.com/porarrirr/yamamura-conjecture/pull/625)
(binomial-fibre compression),
[#670](https://github.com/porarrirr/yamamura-conjecture/pull/670)
(leading-band reciprocal support), and
[#673](https://github.com/porarrirr/yamamura-conjecture/pull/673)
(cubic harmonic reciprocal completion). Mathematical research, exploration;
outside the selected proof graph. No changes to the fixed target, route,
endpoint, toolchain or verification files.

## Exact reciprocal jet and degree bounds

Let \(b=tq\), \(t\) odd, \(q\ge2\), and \(p>b+1\) prime. Work over an
algebraic closure of \(\mathbf F_p\), or use the same identities over an
unramified \(p\)-adic ring with \(q\)-th torsion lifted exactly. Allow any
constant \(c\) in
\[
 G(X)=c+\sum_{k=1}^{b} X^k/k,\qquad
 I(Y)=\frac{c}{(-1)^{t-1}(t-1)!}+
       \sum_{j=1}^{q}\frac{Y^j}{(tj)(tj-1)\cdots(tj-t+1)}.
\]
If \(y^q=1\), \(y\ne1\), and **both** \(X^t-y\) and \(X^t-y^{-1}\)
divide \(G\) over the residue field, put
\[
 P(Y)=I(Y)+Y^{q+1}I(Y^{-1}).
\]
Then \(P\) has multiplicity **exactly \(t+2\)** at \(y\) and \(y^{-1}\).
Consequently, if \(r>0\) distinct nonidentity \(y\)'s meet both conditions,
\[
                         (t+2)r\le q+1.                         \tag{1}
\]
This counts base roots, not the \(tr\) individual members of their fibres.
The earlier \(I\)-budget was \((t+1)r\le q\); the usual cubic reciprocal
completion in \(X\) gives \(3tr\le b+1\). Neither bound was substituted
for a valuation or unit calculation.

If \(c=0\), the two padded endpoint coefficients of \(P\) are zero.
Thus \(P\) has degree at most \(q\) and has the additional root \(0\).
If the \(y\)'s have odd order and \(q\) is even, \(P\) has in addition the
root \(-1\) by reciprocity of padded odd degree \(q+1\). Those roots do
not belong to the tested set, so the stronger bound is
\[
             (t+2)r\le q-1-\mathbf 1_{\{q\ {\rm even}\}}.         \tag{2}
\]
This applies to the actual leading band \(H_b(X)=\sum_{k=1}^b X^k/k\)
below the degree \(N\): take \(b=\lfloor N/p^a\rfloor\), where \(a\) is the
largest power index with \(p^a\le N\). The leading reduction of
\(p^a F_N(X)\) is \(H_b(X^{p^a})\). When \(p\nmid N\), Frobenius permutes
the \(N\)-torsion points, so \(H_b\) suffices for the support test. For (2)
one must restrict to the critical torsion whose order divides \(b\) as
well as \(N\); the claim does not include other torsion. At the boundary
\(b=p-1\) this compression can be identically zero; see the failure note.

## Derivation

Write \(\theta=Y\partial_Y\) and
\(L=\prod_{a=0}^{t-1}(t\theta-a)\). The omitted-factor interpolation from
#625 uses the \(t\) decimated quotient coordinates of \(G\), and works
with constant \(c\) unchanged: the coordinate at exponent zero is
\(c+\sum_{j=1}^q y^j/(tj)\); the other coordinates are
\(\sum_{j=0}^{q-1} y^j/(tj+i)\) for \(1\le i<t\). Applying the operator
with the \(a\)-th factor omitted gives the zero coordinate at \(a=0\)
and \(y\) times coordinate \(i=t-a\) otherwise. Its diagonal evaluations
on \(0,\ldots,t-1\) are nonzero. This gives exact equivalence of
\(X^t-y\mid G\) and \(I^{(j)}(y)=0\) for \(0\le j<t\).
The full identity is
\[
 L I=R(Y):=\sum_{j=1}^qY^j=\frac{Y(Y^q-1)}{Y-1}.
\]
As \(R(y)=0\), this also gives \(I^{(t)}(y)=0\).
The top two coefficients in the ordinary-derivative expansion of \(L\)
are \(a_tY^t\) and \(a_{t-1}Y^{t-1}\), where \(a_t=t^t\) and
\(a_{t-1}/a_t=(t-1)^2/2\). Indeed the top subleading coefficient of
\(\theta^t\) is \(\binom{t}{2}\), by induction applying \(\theta\); the
coefficient of \(\theta^{t-1}\) in \(L\) is
\(-t^{t-1}\binom{t}{2}\). For \(t=1\), the subleading coefficient is zero.

Let \(m=t+1\). Differentiating \(LI=R\) once and twice at \(y\) gives
\[
 I^{(m)}(y)=\frac{q}{t^t y^t(y-1)}\ne0,\qquad
 \frac{I^{(m+1)}(y)}{I^{(m)}(y)}
  =\frac{A}{y}-\frac{2}{y-1},\qquad
 A=q+1-2t-\frac{(t-1)^2}{2}.
\]
Here \(R''(y)/R'(y)=(q+1)/y-2/(y-1)\). The same formulas hold at
\(y^{-1}\) under the simultaneous stationarity hypothesis. The leading
derivative of \(J(Y)=Y^{q+1}I(Y^{-1})\) at \(y\) is
\[
 J^{(m)}(y)=(-1)^m y^{q+1-2m} I^{(m)}(y^{-1})
          =(-1)^t I^{(m)}(y).
\]
For the next derivative, substitution of
\((y+E)^{-1}=y^{-1}-y^{-2}E+y^{-3}E^2+O(E^3)\) gives
\[
 \frac{J^{(m+1)}(y)}{J^{(m)}(y)}
  =\frac{(m+1)(q+1-m)}{y}
   -y^{-2}\frac{I^{(m+1)}(y^{-1})}{I^{(m)}(y^{-1})}.
\]
Subtracting this ratio from the corresponding ratio for \(I\) leaves
\(\bigl[2A-(t+2)(q-t)-2\bigr]/y=-(b+1)/y\).
Since \(t\) is odd, the leading derivatives cancel in \(P\), and
\[
                       P^{(t+2)}(y)
                  = -\frac{b+1}{y} I^{(t+1)}(y)\ne0.             \tag{3}
\]
All relevant factorials are units; this proves exact multiplicity and
nonzero \(P\) when at least one pair is present.

There is also an **all-depth valuation test** for complete relative
fibres. Suppose \(x^t=y\), \(y^q=1\), the residue relative degree over
\(\overline y\) (the reduction of \(y\)) is \(t\), and use Teichmüller
lifts. Write \(\delta=\min(v_pG(x),v_pG(x^{-1}))\). The unit linear
changes of basis from #625 give the minimum of the \(I\)-jet valuations
at both \(y\) and \(y^{-1}\) through order \(t\). Reflection is another
unit triangular change of jet basis, so this is also the minimum of the
valuations of the jets of \(I\) and \(P\) at \(y\) through order \(t\).
It is unchanged on adjoining \(P^{(t+1)}(y)\): modulo every \(p^k\) at
which both coordinate vectors vanish, \(LI=R\) and its first derivative
give the same leading-jet cancellation. When \(\delta>0\), (3) modulo
\(p\) gives \(v_p(P^{(t+2)}(y))=0\). This does not by itself determine
the difference of the two valuations or their angular units.

## Above degree: a genuinely new composite-conductor cut

Take \(N=1859^2=3{,}455{,}881\) (strict Q3), \(p=3{,}469{,}321>N\), and
primitive conductor \(d=N=11^2\,13^4\). At this \(p\) the residue degree
is \(D=10140\) and the relative degree is \(t=169\) over the
order-\(q=20449\) base, where \(f=\operatorname{ord}_q(p)=60\).
The admissible binomial compression factors for this conductor are
exactly \(1,13,169\): test \(j\operatorname{ord}_{d/j}(p)=D\).
Inversion is not Frobenius in the base: \(p^{30}\ne-1\bmod q\).
A primitive stationary orbit and its reciprocal would thus require
two disjoint base orbits of degree 60. All the earlier \(I\)-budgets
allow this, even counting both orbits (at maximal \(t\),
\(170\cdot120=20400\le20449\)). The new degree requirement
\(171\cdot120=20520\le20450\) fails. These paired primitive collisions
are excluded for this \(p\) and all primes \(>N\) in the same residue
class modulo \(N\), an infinite congruence class of primes by
Dirichlet's theorem. This is a support cut, not a claim that an
individual primitive stationary orbit occurs.

The full exact unit at this above-degree prime is \(378427\bmod p\),
a **square**. This rejects using even the new support criterion alone
as a selector. At the same degree the 23-adic normalized product is
instead \(17\bmod23\), a nonsquare; its top base-23 band is 12 at
depth 4. Two separate smaller above-degree arithmetic controls are
\(N=81^2,p=6569\) with full unit \(4444\bmod6569\) and
\(N=169^2,p=28711\) with full unit \(10212\bmod28711\); both are
nonsquares. They are controls, not new implications of (1).

**Limit at prime-power conductors.** For odd square \(N\), the new
counting inequality (1) at maximal \(t>1\) cannot exclude an additional
*single Frobenius orbit with its inverse* when \(d\) is an odd prime
power. This arithmetic limitation is proved in the failure note.
It does not exclude other uses of the exact jet or of (2).

## Below degree: constant-free gain and actual infinite families

At \(N=225^2=50625,\ p=1871\), the strict-Q3 degree lies in leading band
\(b=27\). In the order-27 sector, the relative degree is \(t=3\) and the
base order is 9, of residue degree 2, with inversion in Frobenius.
The old bound \(4\cdot2\le9\) passes; even (1) allows \(5\cdot2\le10\).
The constant-free bound (2) requires \(10\le8\) and excludes this
whole orbit type. It gives the same cut at the three other rows below.

| Root \(s\) | \(N=s^2\) | \(p\) | Whole \(p\)-normalized critical product modulo \(p\) | Sign |
|---:|---:|---:|---:|:---|
| 117 | 13689 | 503 | 229 | square |
| 225 | 50625 | 1871 | 1782 | nonsquare |
| 315 | 99225 | 3581 | 2184 | nonsquare |
| 333 | 110889 | 4013 | 4008 | nonsquare |

These units use the **entire** resultant, not just order 27. Compute
\(\operatorname{Res}(1+X+\cdots+X^{N-1},H_b)\) by geometric doubling
modulo \(H_b\). If the remainder is nonzero of degree \(r\), multiply
its resultant with \(H_b\) by the leading coefficient of \(H_b\)
to the power \(N-1-r\) (the swapped-resultant sign is positive).
The rational discriminant differs from the critical product by the
square \(N\) and has positive sign at odd-square \(N\); the normalization
multiplies by a square.

All four rows have \(H_{27}(1)\ne0\bmod p\). For each of the three
nonsquare rows, replace \(N\) by \(N p^{2j}\), \(j\ge0\). The leading
band stays 27, the normalized critical product modulo \(p\) becomes
the old unit to the odd power \(p^{2j}\) times
\(H_{27}(1)^{p^{2j}-1}\), by
\[
  S_{Np^{2j}}(X)\equiv S_N(X)^{p^{2j}}(X-1)^{p^{2j}-1}\pmod p.
\]
The Frobenius substitution in \(H_b\) leaves the product unchanged
in \(\mathbf F_p\). Thus each tower has a nonsquare discriminant;
each returns to strict Q3 infinitely often because \(\log_2(p^2)\)
is irrational. The first nontrivial strict-Q3 returns are at
\(j=7,5,1\) respectively, with independent modular-resultant replays.
This uses a verified full-unit anchor, not just the exclusion of a
possible collision.

## Replay and proof status

From the repository root (Python 3.12.16, python-flint 0.9.0,
SymPy 1.14.0):
```sh
python3 Yamamura/Research/check_reciprocal_fibre_saturation.py
python3 Yamamura/Research/check_reciprocal_fibre_saturation.py --large-full-resultant
python3 -m unittest discover -s tests
python3 scripts/verify.py
```
The ordinary Python replay checks 366 decimated operator rows, 16
synthetic local jet rows (not claims of actual stations), the actual
cubic reciprocal packet \(n=21,p=41\), 6624 prime-power intervals,
five complete-log boundary controls, the composite and below-band
cases (including direct checks without geometric doubling), and all
the stated small full-unit residues. The optional test computes both
degree-3,455,881 full resultants with FLINT; allow about 90 seconds
and 0.9 GiB. Lean/Mathlib 4.36 passed the ordinary 4,204-job verifier,
both kernel replays and eight tests. All program arithmetic is exact.

The Lean module proves the square-zero first-order expansion, the
symbolic reflected-jet difference and nonvanishing algebra, both
multiplicity packing lemmas, and the finite order/power arithmetic on
the listed anchors. The differential-operator linkage, the complete
unramified all-depth transfer, and actual resultants are respectively
written mathematics and exact external checks, not Lean end-to-end
results.

**First remaining goal:** connect an adaptively forced stationary packet
or angular obstruction to the *full* discriminant for every prescribed
strict-Q3 degree. Support exclusion and the infinite towers do not give
pointwise coverage; the actual angular-square examples show why.
