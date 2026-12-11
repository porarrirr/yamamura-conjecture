# Tame trace curvature and normalized precision without lifting a root

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1),
[#11](https://github.com/porarrirr/yamamura-conjecture/pull/11) (first
stationary residue without lifting),
[#24](https://github.com/porarrirr/yamamura-conjecture/pull/24) (half-degree
trace norm), [#64](https://github.com/porarrirr/yamamura-conjecture/pull/64)
(above-degree split stationary representatives),
[#455](https://github.com/porarrirr/yamamura-conjecture/pull/455) (unlabeled
depths), [#478](https://github.com/porarrirr/yamamura-conjecture/pull/478)
(reciprocal min via a normalized derivative),
[#561](https://github.com/porarrirr/yamamura-conjecture/pull/561)
(stationary trace derivatives), and
[#46](https://github.com/porarrirr/yamamura-conjecture/pull/46) and
[#628](https://github.com/porarrirr/yamamura-conjecture/pull/628) (leading
last-band complements),
[#653](https://github.com/porarrirr/yamamura-conjecture/pull/653)
(short-gap angular modulo \(p\)). The new ingredients are the
closed **curvature of the actual product**, a uniform precision gain
below as well as above the degree, and the necessary cubic correction
in characteristic 3. The fixed target, graph, active route and tooling
are unchanged.

## Pairing and exact curvature

Let \(n=2m+1\), \(p\) odd and \(p\nmid n\). Put
\(a=\lfloor\log_p n\rfloor\) and \(G(X)=p^aF_n(X)\), a polynomial integral
at \(p\). Let \(S(Y)=1+\sum_{j=1}^m T_j(Y)\) be the monic trace polynomial,
where \(T_j(x+x^{-1})=x^j+x^{-j}\). If \(u=x+x^{-1}\) and
\(x^n=1,\ x\ne1\), all of \(x,x-1,x+1,S'(u),u^2-4\) are units
at the corresponding unramified place. This follows from tameness,
odd \(n\), simple nonidentity torsion, and the two-to-one trace map.

Perform one Horner fold in \(X^2-YX+1=0\):
\[
G(X)=A(Y)+X B(Y)\quad \bmod (X^2-YX+1).
\]
Then the actual reciprocal norm and contrast are
\[
P(Y)=A^2+YAB+B^2,\qquad
W(Y)=A-B=\frac{xG(x^{-1})-G(x)}{x-1}.
\]
The contrast formula holds where the quotient is defined, and the
polynomial \(A-B\) works everywhere. At an exact trace node,
\[
P'(u)=0,\qquad P''(u)=\frac{p^a n\,W(u)}{u^2-4}.
\]
Indeed \(G'(x)=p^a(1+\cdots+x^{n-1})\) and the second derivative
of \(G\) at a critical root is \(p^a n/(x(x-1))\). Differentiate
\(G(x)G(x^{-1})\) twice and divide by \((1-x^{-2})^2\), the square
of the derivative of the trace map; all other chain terms are zero
at the node and the stated fraction results.

If \(d=v_p(P(u))\) and \(r\) is the smaller of the two normalized
depths of \(G(x),G(x^{-1})\), then
\[
r=\min(v_p A(u),v_p B(u))
  =\min\bigl(v_p W(u),\lfloor d/2\rfloor\bigr).
\]
The first equality comes from the invertible quadratic evaluation
matrix. For the second, unequal depths give valuation of the
difference equal to the smaller; equal depths are recovered from
half the sum. Thus the unordered depths are \(r,d-r\). In particular
normalized curvature \(P''(u)/p^a\) distinguishes a double reciprocal
collision from a one-sided zero at every tame \(p\), including at
primes below the degree. An exact degree bound on possible witnesses
does **not** follow.

## Evaluating without lifting the trace root or its monic factor

Work in the arbitrary monic lift of any irreducible factor of
\(\bar S\), an unramified local algebra. Let \(z\) be any representative
of the residual trace; it has a unique nearby lift \(\alpha\) with
\(S(\alpha)=0\). The two lifts of \(X^2-zX+1\) can be compared to the
two corresponding lifts above \(\alpha\) in an étale extension.
For each factor, Taylor expansion at \(x\), with the first derivative
zero and \(G'\) coefficientwise divisible by \(p^a\), shows that its
value changes by a multiple of \(p^{a+2}\). In detail, the coefficient
of each displacement term of degree \(j\ge2\) has valuation at least
\(a-v_p(j)\), and \(j-v_p(j)\ge2\) for odd \(p\). It follows that
\[
\begin{split}
\min(v_p A(z),v_p B(z),a+2)&=\min(r,a+2),\\
v_p(P(z)-P(\alpha))&\ge a+2+\min(r,a+2).
\end{split}
\]
The extra \(r\) is the product's gain when **both** reciprocal
values are divisible. It applies also at \(p=3\). In particular,
when both depths are at most \(a+1\), their sum and the normalized
unit are obtainable from \(P(z)\) alone, with no root lifting. For
\(a=0\) and double depth one, this gives the exact angular residue
modulo \(p^3\) from the arbitrary representative.

For the boundary depth of a single side we need one more digit.
Use \(\Delta=S(z)/S'(z)\equiv z-\alpha\pmod{p^2}\).
Put \(K\) for the explicit integral polynomial satisfying
\[
P'(Y)=p^a S(Y)K(Y),\quad
K=\frac{x^{m+1}G(x^{-1})-x^{-m-1}G(x)}{x-x^{-1}} .
\]
The formula follows by the reciprocal relation on the geometric
derivative as a polynomial identity, not just at roots. In
practice, fold \(x^{-m-1}G(x)\) modulo \(x^2-Yx+1\); \(K\) is
minus its coefficient of \(x\), and \(K'\) is computed by
differentiating the same short recurrence. In particular \(K\)
is integral. The second divided Taylor coefficient after
factoring \(p^a\) is \(S'K/2\), the third is
\((S'K'+S''K/2)/3\).
One obtains the exact modulus-\(p^{a+3}\) recovery
\[
P(\alpha)\equiv P(z)
 - \frac{p^a n W(z)}{2(z^2-4)}\,\Delta^2
 - {\bf 1}_{p=3}\,p^a(S'(z)K'(z)+S''(z)K(z)/2)\,\Delta^3/3 .
\]
Here \(\Delta^3/3=9(\Delta/3)^3\) is integral when that term is used.
For \(j\ge3\), \(j-v_p(j)\ge3\) except at \(j=p=3\); that exception
explains the entire extra term. Replacing \(\alpha\) by \(z\) in
the integral coefficients only changes the omitted digit, and
\(\Delta\) gives the correct displacement for the quadratic and
cubic terms to the stated modulus. If the resulting depth is still
unresolved, the witness solver explicitly returns unknown rather
than assuming a parity.

For a full local computation, factor \(\bar S\), not \(F_n\)
or the discriminant, and take the residue-field norm of each
recovered normalized trace unit. At trace degree \(f\) the
valuation contribution is \(fd\), irrespective of reciprocal
splitting. For odd-square \(n\) the full resulting class is
the actual rational discriminant's local class, because the
factor \(n\) is square and the scale \(p^{a(n-1)}\) is even.
The production checker computes certificates with the
unlifted representatives; independent exact trace lifts are
used only in the verification checks.

### Tame primes below the degree: the small leading trace modulus

When \(p\le n\), let \(b=\lfloor n/p^a\rfloor\), \(H_b=\sum_{j=1}^b
X^j/j\). In the residue field, \(G(x)=H_b(x^{p^a})\). If \(L(Y)\) is the
trace norm of \(H_b(x)\), of degree at most \(b-1\), then at every trace
node \(\bar P(Y)=L(Y)^{p^a}\). It follows that the active factor is
\(D=\gcd(\bar S,L)\); the complementary unit product is
\(\operatorname{Res}(\bar S/D,L)\), since the Frobenius power acts
trivially on that rational residue-field product. This gcd and
regular resultant can be evaluated using only moduli of degree at
most \(2(b-1)\): take \(\bar S\bmod L\), then \(\bar S\bmod DL\);
exactly divide the latter remainder by \(D\) to find
\((\bar S/D)\bmod L\). In the resultant keep the leading-coefficient
degree-loss factor. A three-state trace recurrence computes both
remainders by binary powering. Only \(D\) is factored and the
unlifted jet evaluation is applied to its factors. The checker
also implements a separate original \(X\)-coordinate route, with
binary geometric sums and Hensel evaluation of the active roots.

## Actual controls

* \(n=25,p=31\): at the two active traces, each pair has depths
  \((0,1)\); the whole local valuation is 2 and its normalized
  unit is 29, nonsquare. Compare the known nonsplit reciprocal
  double \(n=21,p=41\): one trace has depths \((1,1)\), whole
  normalized product valuation 2 and unit 22. Same valuation,
  genuinely different pair structure.
* Below the degree, \(n=21^2,p=13\) has \(a=2\); at the conductor-3
  trace the arbitrary-representative error has valuation exactly
  \(a+2=4\), so a further digit cannot be read uncorrected.
  At the strict-Q3 square \(117^2,p=11\) with \(a=3\), the
  actual conductor-3 reciprocal pair has depths \((1,1)\);
  the error has valuation exactly \(a+3=6\). The small trace
  calculation and the independent original-coordinate calculation
  both give **the full normalized pair (valuation, unit) = (2, 2)
  modulo 11**, a nonsquare unit, not just a conductor result.
* The cubic correction is genuinely required at strict-Q3 \(n=25,p=3\):
  use the degree-two trace ring with modulus \(Y^2+Y-1\) and
  representative \(z=Y+3\), \(a=2\). Modulo \(3^5\) in its basis
  \((1,Y)\), the uncorrected pair is \((116,152)\); subtracting
  only the quadratic term gives wrong \((197,71)\); the cubic
  term gives the correct \((197,152)\). This is a precision
  counterexample, not a nonsquare at 3.
* At the already covered \(29^2,p=9281\), the one-sided active
  trace has residue 7634 and normalized trace-unit digit 5011;
  this independently confirms the isolation side of #623.

The Python replay compares 1,036 algebraic trace cases with
independent lifts, with 23 cases rejecting a quadratic-only rule at
\(p=3\). Lean checks the exact quadratic/contrast/curvature
algebra, representative error factor, Taylor exponent bounds,
and selected residue arithmetic. The number-field and
polynomial differential identifications and whole trace tests
are written mathematics and exact external computation.
Exact Python 3.12.16/SymPy 1.14 replay: 4.98 s, 46,524 KiB.
Lean/Mathlib 4.36 verifier passed all 4,204 jobs and both kernel replays;
eight tests passed, with 5 direct/3,287 transitive research imports.
```sh
python3 Yamamura/Research/check_tame_trace_curvature.py
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

**Remaining:** guarantee a usable prime for every Q3 odd square.
The extra digits certify or reject particular local candidates but
do not guarantee existence.
