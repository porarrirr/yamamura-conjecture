# Binomial fibre multiplicity of the above-degree stationary product

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1),
[#550](https://github.com/porarrirr/yamamura-conjecture/pull/550) (decimated
coordinates), [#623](https://github.com/porarrirr/yamamura-conjecture/pull/623)
(above-degree joint degree bound), [#624](https://github.com/porarrirr/yamamura-conjecture/pull/624)
(below-degree reflection). Target/exploration; fixed target, result, graph,
route and tools unchanged.

## Exact statement

Let \(n=tq\), \(t\ge1\), and \(p>n\) be prime. For \(y^q=1\), \(y\ne1\) in
an algebraic closure of \(\mathbb F_p\), define the degree-\(q\) polynomial
\[
I(Y)=\frac{1}{(-1)^{t-1}(t-1)!}
       +\sum_{j=1}^q\frac{Y^j}{(tj)(tj-1)\cdots(tj-t+1)}.
\]
All denominators are units. For \(F_n=1+\sum_{k=1}^n X^k/k\), the following are
equivalent:

1. The entire binomial fibre \(X^t=y\) is stationary: \(X^t-y\mid F_n\).
2. \(I,I',\ldots,I^{(t)}\) vanish at \(y\).
3. \(I\) has a root of multiplicity exactly \(t+1\) at \(y\).

The single compressed polynomial encodes complete fibres, including the
constant coordinate; it is not asserted to encode isolated roots in a
reducible fibre. If \(x^n=1\) and the relative degree over \(x^t=y\) is \(t\),
then \(F_n(x)=0\) forces the full fibre condition. In particular if
\(f=[\mathbb F_p(y):\mathbb F_p]\), the new necessary bound is
\[
                      (t+1)f\le q .
\]
This is stronger than the \(f\le q-t\) bound of #623 in general and is
never weaker when \(q\ge t+1\). For \(q\le2t+1\) it excludes any nonsplit
base \(y\) and leaves at most one complete stationary fibre at a given
\(p,t,q\).

## Derivation

In the quotient by \(X^t-y\) the coefficients of \(F_n\) are
\[
A_0(y)=1+\sum_{j=1}^q\frac{y^j}{tj},\qquad
A_i(y)=\sum_{j=0}^{q-1}\frac{y^j}{tj+i}\quad(1\le i<t).
\]
Put \(\theta=Y\,d/dY\) and \(D_a(T)=\prod_{0\le b<t,\,b\ne a}(T-b)\).
The operator \(D_0(t\theta)\) applied to \(I\) produces \(A_0(Y)\).
For \(a=t-i\ne0\), it produces \(YA_i(Y)\): on a positive-degree monomial
it cancels every factor of the falling factorial except \(tj-a\);
on the constant, the \(a\ne0\) operator has a factor \(t\theta\), while
\(D_0(0)=(-1)^{t-1}(t-1)!\) normalizes the constant to one.

The \(D_a\) form a basis for the polynomials in \(T\) of degree below \(t\):
at \(b=0,\ldots,t-1\) their evaluation matrix is diagonal with unit entries.
Since \(y\ne0\), full fibre stationarity is therefore equivalent to
\(\theta^j I(y)=0\) for \(0\le j<t\), or to ordinary derivatives of the
same orders vanishing. This last change of basis is triangular with
unit leading coefficients \(y^j\).

The full monic degree-\(t\) operator gives
\[
                 \prod_{b=0}^{t-1}(t\theta-b) I
                    = \sum_{j=1}^q Y^j.
\]
At \(y\) its right hand side is zero, so when all lower derivatives
vanish, \(I^{(t)}(y)=0\) as well. Differentiate the identity at that
point: every derivative on the left vanishes except the top derivative of
\(I\) multiplied by \(t^t y^t\), and the right hand side is the derivative
of \(Y(Y^q-1)/(Y-1)\), equal to \(q/(y-1)\). Thus
\[
                   I^{(t+1)}(y)=\frac{q}{t^t y^t(y-1)}\ne0.
\]
Factorials up through order \(t+1\) are units in the relevant range
(\(q\ge2\)), and the multiplicity is exactly as stated. Frobenius
conjugates of \(y\) are distinct roots of the same multiplicity, giving
the degree bound. This also proves the explicit exact compressed test:
take the gcd of \(1+Y+\cdots+Y^{q-1}\) with \(I,I',\ldots,I^{(t)}\).
Its roots are precisely the fibres, and its coprimality with
\(I^{(t+1)}\) is automatic.

For an actual above-degree stationary \(x\) of relative degree \(t\)
over \(y=x^t\), its minimal polynomial is \(X^t-y\). As in #623,
\(t\mid n\) follows from reducing \(X^n-1\) modulo that polynomial, and
\(y\ne1\) if \(t>1\) by irreducibility. When \(t=1\) the nonidentity
condition already holds at an actual critical root of \(F_n\), since
\(F_n'(1)=n\) is a unit.

## The same transform gives exact valuation, not just support

Lift the critical root \(x\) and \(y=x^t\) to the corresponding unramified
\(p\)-adic fields, where \(x^n=1\), \(y^q=1\), and keep the relative degree
hypothesis on the **residue** of \(x\). The \(t\) powers
\(1,x,\ldots,x^{t-1}\) are an integral basis over the lower unramified field:
they reduce to a field basis and hence have unit change-of-basis determinant.
Thus the normalized valuation of \(F_n(x)\) is the minimum of the valuations
of the \(A_i(y)\). The omitted-factor and Euler-to-ordinary derivative
basis changes above have unit determinants in the lower ring of integers,
so they preserve membership of the whole coordinate vector in \(p^k\)
for every \(k\). The full operator identity gives the \(t\)-th derivative
as an integral combination of the lower derivatives at \(y\).
Consequently
\[
                 v_p(F_n(x))=\min_{0\le j\le t} v_p(I^{(j)}(y)).
\]
This exact transform yields the contribution of an orbit, after multiplying
by its absolute residue degree \(tf\). It does not establish the presence
of that orbit at any prescribed degree, and a different conductor or
relative-length sector can still cancel its contribution.

## Reproduction and positive controls

* **Strict Q3:** \(n=57^2=3249,\ p=3251,\ t=19,\ q=171\).
  For each conductor \(361,1083,3249\) the order of \(p\) is 342 and the
  order at the conductor divided by 19 is 18. These blocks pass the
  #623 arithmetic bound \(18\le171-19\) but fail \(20\cdot18\le171\).
  The compressed gcd tests independently exclude their corresponding
  degree-18 lower torsion. The full derivative resultant is \(1648\bmod3251\),
  a **nonsquare unit**: \(1648^{1625}\equiv-1\bmod3251\).
  The rational discriminant has the same squareclass there, since
  its factor \(n\) is square and the discriminant sign is positive.
  This latter computation uses **all** conductor factors, including their
  units, not just the support exclusions. Independently compute the
  individual eight factors and multiply; their residues are
  \(2531,1013,142,538,235,2814,2943,1188\) in ascending conductor order.
  This is a certificate at an individual degree, not a uniform theorem.
* **Genuine multiple root and lift:** \(n=16,p=31,t=2,y=-1\),
  outside the odd-square goal. The irreducible fibre \(X^2+1\) is real
  support modulo 31, \(I\) has multiplicity exactly three, and the
  derivatives through order two are \(279,806,403\bmod31^2\).
  The actual quotient coefficients are \(31,651\bmod31^2\), giving
  exact valuation one at each degree-two root. This checks the method
  on an actual positive fibre rather than only on exclusions.

Exact external replay includes 320 extension-valid polynomial gcd and
coefficient checks and 994 lifted valuation-transform controls.
Lean checks the omitted-factor interpolation and basis transfer, exact
multiplicity from the derivative criterion, degree packing, order data,
the unit symbol and the positive lift data. The Euler linkage, the
unramified extension argument and the whole resultant calculation are
written mathematics or independently executed exact arithmetic.
Exact Python 3.12.16/SymPy 1.14 replay passed (5.09 s, 48,092 KiB).
Lean/Mathlib 4.36 verifier: 4,204 jobs, both kernel replays and eight tests passed;
6 direct / 3,298 transitive imports.
```sh
python3 Yamamura/Research/check_binomial_fiber_multiplicity.py
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

**Remaining:** a pointwise selector that guarantees an odd valuation or
a nonsquare angular unit in the full discriminant for every Q3 odd
square. More support exclusions alone cannot imply existence.

## Lean verification status

`Yamamura.Research.BinomialFiberMultiplicity` compiles under Lean 4.36 and is kernel-checked: the inverse falling-factorial interpolation basis change, diagonal/off-diagonal operator algebra, omitted-degree packing, and multiplicity bridges behind the exact fiber compression `(t+1)f≤q`. Registered as graph node `binomial-fiber-multiplicity-input`. The Euler linkage derivation, unramified valuation identity, and resultant arithmetic remain unformalized.
