# Above-degree relative conductor exclusion and joint residue bound

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1),
[#550](https://github.com/porarrirr/yamamura-conjecture/pull/550) (relative harmonic
coordinates), [#557](https://github.com/porarrirr/yamamura-conjecture/pull/557)
(leading-band support), [#598](https://github.com/porarrirr/yamamura-conjecture/pull/598)
(below-degree upper-conductor cutoff), and [#622](https://github.com/porarrirr/yamamura-conjecture/pull/622)
(clipped leading bands). Exploration; fixed target, result, graph, route and tools unchanged.

## Exact bound

Let \(p>n\) be prime and \(F_n(X)=1+\sum_{k=1}^n X^k/k\).
For any \(x\) over \(\mathbb F_p\) with \(x^n=1\), any integer \(t\ge2\),
and \(y=x^t\), suppose
\[
 [\mathbb F_p(x):\mathbb F_p(y)]=t.
\]
Then \(t\mid n\), \(y\ne1\), and a necessary condition for \(F_n(x)=0\) is
\[
      t^2+[\mathbb F_p(x):\mathbb F_p]\le n .
\]
In particular all relative degrees \(t\ge\sqrt n\) are excluded.
This concerns actual full \(F_n\) at probes **above** the degree, not a
leading harmonic digit normalized below it.

## Proof: eliminate the highest numerator coefficient

Over \(\mathbb F_p(y)\), the monic minimal polynomial of \(x\) is \(X^t-y\).
Writing \(n=tq+r\) gives \(x^r=y^{-q}\) and forces \(r=0\), since \(0<r<t\)
would yield a lower-degree relation. If \(y=1\), \(X^t-1\) has the
factor \(X-1\) and is not irreducible at \(t\ge2\). Therefore
\(y^q=1\ne y\) and \(q\ge2\).

Assume \(F_n(x)=0\). Comparing its coordinates in the power basis
\(1,x,\ldots,x^{t-1}\) gives
\[
  \sum_{j=0}^{q-1}\frac{y^j}{i+tj}=0
       \quad (1\le i\le t-1).
\]
The constant term of \(F_n\) contributes only to the omitted \(i=0\)
coordinate. For the \(t-1\) displayed coordinates every denominator is
between 1 and \(n\), so is a unit. Let
\[
 Q(Z)=\sum_{j=0}^{q-1}y^j\prod_{\substack{0\le k<q\\k\ne j}}(Z+tk).
\]
The coefficient at \(Z^{q-1}\) vanishes, since
\((y-1)\sum y^j=y^q-1=0\). Moreover \(Q(0)=t^{q-1}(q-1)!\ne0\).
Clearing denominators in the row equations shows that \(Q\) has the
\(t-1\) distinct roots \(1,\ldots,t-1\). Thus \(q-2\ge t-1\), i.e.
\(q\ge t+1\), already excluding the critical equality \(q=t\).
A naive degree-\((q-1)\) count would miss equality.

## Proof: joint bound and explicit tests over \(\mathbb F_p\)

Write \(Q=P U\), \(P(Z)=\prod_{i=1}^{t-1}(Z-i)\) and
\(m=q-t\). We have \(\deg U\le m-1\). At all \(q\) poles of the
rational sum, direct evaluation gives
\[
 U(-ti)=(-1)^{i-t+1}t^{q-1}\gamma_i y^i,\qquad
 \gamma_i=\frac{i!\,(q-1-i)!}{\prod_{k=1}^{t-1}(ti+k)} .
\]
The factors of the numerator and denominator are units at \(p>n\).
At any consecutive \(m+1\) poles with starting index \(a=0,\ldots,t-1\),
the \(m\)-th finite difference of \(U\) vanishes. After division by the
nonzero common factor, this yields
\[
  B_a(y)=0,\qquad
  B_a(Y)=\sum_{j=0}^{m}\binom mj\gamma_{a+j}Y^j\in\mathbb F_p[Y].
\]
Equivalently, use interpolation with alternating binomial weights; the
signs from the residues remove the alternating signs. Every \(B_a\)
has degree exactly \(m\), with nonzero constant and leading coefficients.
The minimal polynomial of \(y\) divides all these explicit polynomials
(and \(Y^q-1\)). In particular \(f=[\mathbb F_p(y):\mathbb F_p]\le m\).
Since \([\mathbb F_p(x):\mathbb F_p]=tf\) and \(n=tq\), this proves the
joint bound. The intersection of the \(B_a\) can be used for stronger
specific exclusions without computing a whole discriminant.

## Prime-power and square conductor consequences

At \(p>n\) the critical points of \(F_n\) in this resultant calculation
are the nonidentity \(n\)-th roots of unity: the derivative is
\(1+X+\cdots+X^{n-1}\) and its value at 1 is \(n\ne0\).
The derivative is monic and separable modulo \(p\), and \(F_n\) is integral
at \(p\). Its discriminant differs from that resultant by a \(p\)-adic
unit, so the conductor blocks which the theorem excludes really have
valuation zero, not merely even valuation.

* For a prime square \(n=\ell^2\), the order of \(p\) modulo \(\ell^2\)
  is either its order modulo \(\ell\) or \(\ell\) times that order.
  If \(p^{\ell-1}\not\equiv1\bmod\ell^2\), the order jumps by \(\ell\)
  and the primitive \(\ell^2\) block is a unit, by \(t=\ell\).
  The entire valuation at this \(p\) comes from conductor \(\ell\).
  No converse is claimed: without a jump, the primitive block may
  still be a unit. For any odd square root \(s>1\), the same top-block
  exclusion works if \(p\equiv1\bmod s\) and
  \(\gcd((p-1)/s,s)=1\): order modulo \(s^2\) is then \(s\).
* For \(n=\ell^{2h}\) and \(\ell\) odd, put
  \(f_0=\operatorname{ord}_{\ell}(p)\) and \(e=v_\ell(p^{f_0}-1)\).
  The order at level \(k\ge1\) is \(f_0\ell^{\max(0,k-e)}\),
  by lifting the multiplicative order. At any conductor \(\ell^j\)
  with \(h+e\le j\le2h\), the order ratio between levels \(j\) and
  \(j-h\) is \(\ell^h\). Use \(t=\ell^h\) to make that whole block
  a unit. In particular \(e=1\) excludes all upper-half conductors.
  This uniform upper-range exclusion is for \(p>n\); the proof cannot be
  carried down to \(p\le n\), where the denominators can vanish.

## Exact controls

* **Actual full witness, strict Q3:** \(n=841=29^2,\ p=9281\).
  The order jumps, hence the primitive 841 block is a unit. In conductor
  29 the unique stationary residue is 4267; its Hensel lift modulo
  \(p^2\) is 24209115 with value \(3061p\bmod p^2\).
  Therefore the **full rational discriminant** has valuation 1.
  All primitive roots of conductor 29 are checked, plus an independent
  modular polynomial gcd for each of conductors 29 and 841. This is
  a certificate at an already covered degree, not a first degree coverage.
* **Strict-Q3 unit controls:** \(n=3^8=6561,\ p=6577,\ e=1\); all
  upper-half conductor blocks are excluded uniformly and all eight
  conductors separately checked in actual binomial bases.
  At the composite-root degree \(21^2=441,\ p=463\) the
  top-block exclusion is separately reproduced by an independent gcd.
* **The extra \(tf\) is genuinely usable:** at the strict-Q3 square
  \(n=20169^2=406788561,\ p=407505019\), write
  \(t=19683,\ q=20667\). The orders modulo \(q\) and \(n\)
  are \(6806\) and \(133962498=t\cdot6806\). Thus a primitive
  \(n\)-th root has the required relative degree \(t\).
  Here \(t^2<n\), but \(6806>q-t=984\), so the joint bound
  excludes the primitive conductor. This is an order certificate
  using the general theorem, **not** a dense evaluation of that degree.

Lean checks the numerator construction, clearing and degree drop,
nonzero evaluation, root-count contradiction, transfer from a nonzero
test polynomial to the minimal-polynomial degree bound, and selected
exact modular data. The basis and interpolation derivations, order
lifting, conductor product and checks of all residual roots are
written mathematics with external exact controls. Exact Python 3.12.16/SymPy
1.14 replay passed (2.94 s, 85,492 KiB). Lean/Mathlib 4.36 verifier passed
4,204 jobs and both kernel replays; eight tests passed, with 8 direct and
3,628 transitive imports. Replay:
```sh
python3 Yamamura/Research/check_above_degree_relative.py
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

The outstanding obligation is **existence** of a suitable odd full
valuation or nonsquare unit for each strict-Q3 odd square. This removes
a block from some cancellation equations but does not assert that a
prime with a surviving lower-conductor witness exists at every degree.

## Lean verification status

`Yamamura.Research.AboveDegreeRelative` compiles under Lean 4.36 and is kernel-checked: the row numerator degree drop, clearing, nonzero and root-count argument, geometric zero, and exact modular data behind the joint residue-degree support criterion `t²+[Fp(x):Fp]≤n`. Registered as graph node `above-degree-relative-input`. The basis derivation, order lifting, and full conductor linkage remain unformalized.
