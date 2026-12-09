# Carry sweep and relative angular unit at degree-exceeding primes

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7561631574)),
#181, #277, #455, #462, #465–#468. Mathematical research, exploration.

The point is to test the actual angular rescue condition from #467 without
assuming parity isolation or enlarging a finite verified frontier. The
complete split sweep is linear in the prime once its generator is given.
A reflected sweep and a lower-degree relative norm handle a family of
partially split primes too. Neither formula gives pointwise prime existence.

## 1. Exact carry recurrence and complete split sweep

For an odd prime \(p\), let \(C_p(a)=(a^p-a)/p\bmod p\) for integer lifts.
Fermat's little theorem makes this integral, including at \(p\mid a\).
In \(\mathbb F_p\),
\[
 C_p(ab)=aC_p(b)+bC_p(a), \qquad C_p(a-pk)=C_p(a)+k.
\]
These follow by expanding \(a^p=a+pC_p(a)\) modulo \(p^2\) and the
binomial congruence \((a-pk)^p\equiv a^p\pmod{p^2}\).
Therefore if \(g\) is a primitive root, \(a_j\) the least positive residue
of \(g^j\), and \(ga_j=a_{j+1}+pk_j\), then
\[
 C_p(a_{j+1})=gC_p(a_j)+a_jC_p(g)+k_j.
\]
This is the Lerch primitive-root recurrence in the weighted
\(C_p(a)=a q_p(a)\) normalization. In particular it is not claimed as
a new Fermat-quotient algorithm. Only \(C_p(g)\) requires a modular power.
The whole table costs \(p-1\) steps and \(O(p)\) words, given a generator.
Take \(C_p(0)=0\), \(C_p(p)=-1\) at endpoints. See the classical Fermat
quotient identities in [Sondow, *Lerch Quotients*](https://arxiv.org/abs/1110.3113);
the primitive-root recurrence also appears in the [Lerch reference implementation](https://github.com/veljkovranic/lerch).

Let \(p=mn+1\), \(n\) odd, \(m>1\) even. Put
\(L_p(X)=\sum_{j=1}^{p-1}X^j/j\). The first-digit Granville congruence
or elementary binomial expansion gives
\(L_p(x)=C_p(x-1)-C_p(x)\bmod p\).
The \(\mu_m\)-sum of \(L_p\) at the roots of \(X^m-y^m\) keeps exactly
indices divisible by \(m\), and
\(F_n(y^m)=1+\sum_{\omega\in\mu_m}L_p(\omega y)\) mod \(p\).
Pair \(x,-x\) in that sum:
\(L_p(x)+L_p(-x)=C_p(x-1)-C_p(x+1)\).
Thus for \(h=g^n\), \(y=g^j\) and \(0\le j<n\),
\[
 F_n(y^m)=1+\sum_{i=0}^{m/2-1}
 \bigl(C_p(x_i-1)-C_p(x_i+1)\bigr),
 \qquad x_i=\langle yh^i\rangle_p .
\]
The map covers \(\mu_n\) exactly once. The sweep uses \((p-1)/2\)
lookup pairs, giving the complement product at nonzeros and the exact
set of zero residues without DFTs or factoring \(F_n\bmod p\).
At zeros, evaluate the actual polynomial at the integer residue
modulo \(p^2\); stationarity follows from \(F_n'=G_n\).

## 2. Reflected sweep and residual relative norm

Let \(k\) be a proper divisor of odd \(n\), \(p=n+k+1\) prime. The split
critical roots are exactly the nonidentity elements of \(\mu_k\).
Changing \(j\) to \(p-j\) in the tail of \(L_p\) proves
\[
 F_n(x) = 1+L_p(x)+x\bigl(F_k(x^{-1})-1\bigr) \pmod p
\]
for \(x\ne0\) in \(\mathbb F_p\). The preceding sweep computes
\(F_k(x^{-1})\) since \(k\mid(p-1)\) and \((p-1)/k\) is even.
The split sweep by itself cannot certify the full angular unit.

For that purpose suppose \(n=tk\) with \(t\mid k\), and group
\(F_n(X)=\sum_{i=0}^{t-1} X^i H_i(X^t)\) modulo \(p\).
For \(Y\in\mu_k\), define \(N(Y)=\operatorname{Res}_X
(X^t-Y,\sum_i X^i H_i(Y))\).
The critical roots that are in \(\mu_k\) correspond exactly to whole
fibres with \(Y\in\mu_{k/t}\): \(X^k=Y^{k/t}\).
The product of \(F_n\) over **all remaining** roots is therefore
\[
 R_{\rm out}
 =\operatorname{Res}_Y\left(\frac{Y^k-1}{Y^{k/t}-1},\,N(Y)\right).
\]
For \(t=3\), the determinant of multiplication in the algebra \(X^3=Y\)
is \(A^3+B^3Y+C^3Y^2-3ABCY\), where \(A,B,C\) are the three rows.
All row arithmetic can be done modulo \(1+Y^{k/3}+Y^{2k/3}\), so a
large full-degree Sylvester determinant is unnecessary.

If \(R_{\rm out}\ne0\) and the zero split residues are all depth one,
the actual normalized resultant unit is the product of the split
nonzero units, the actual stationary digits at the split zero roots,
and \(R_{\rm out}\). For \(n\) an odd square the rational discriminant
has the same squareclass as this resultant. Thus the overlooked
nonsplit factor can **reverse** the conclusion from the split sweep
alone, rather than merely contribute an even residue degree.
This exact relative norm identity does not require the stationary
digits at nonsplit roots when \(R_{\rm out}\ne0\).

## 3. Weighted finite-logarithm filter for every above-degree prime

Now take any odd \(n<p\), \(k=\gcd(n,p-1)\), \(n=tk\), \(p-1=rk\).
Thus \(t<r\). In any unramified extension containing a chosen \(y\)
and all \(\mu_r\) (the latter are already in \(\mathbb Z_p\)), put
\(z=\omega y\), and define
\[
 Q_p(z)=\frac{1-z^p-(1-z)^p}{p},\qquad
 D_p(z)=\sum_{a=1}^{p-1}\frac{z^a}{a^2}\pmod p .
\]
Then the actual polynomial has the weighted angular formula
\[
 F_n(y^r)\equiv 1+
 \sum_{\omega\in\mu_r}\sum_{b=0}^{t-1}
 z^{bp}\{Q_p(z)-p D_p(1-z)-bp D_p(z)\}\pmod{p^2}.
\]

Indeed, for \(j=1,\ldots,k\), set \(a=rj-b\).
The coefficient denominator identity is
\(r(j+bk)=a+bp\), so
\(1/(j+bk)\equiv r/a-rbp/a^2\pmod{p^2}\).
A root-of-unity sum selects \(a\equiv-b\pmod r\); this is exactly the
range \(a=rj-b\), \(1\le a\le p-1\), since \(0\le b<t<r\).
The exponent becomes \(a+bp=r(j+bk)\).
The lifted logarithm contributes \(Q_p(z)-pD_p(1-z)\) by the
Granville congruence (proof and citation in #467). The other term
comes from the denominator correction. No assumption that \(y\) is
rational or a critical point is used in this polynomial congruence.

For higher precision \(p^h\) one can keep the coefficient
expansion through degree \(h-1\), with the actual lifted finite
polylogarithms. Explicitly the bracket is
\[
 \sum_{d=0}^{h-1}(-bp)^d
 \left(\sum_{a=1}^{p-1}\frac{z^a}{a^{d+1}}\right)\pmod{p^h}.
\]
This follows directly from the finite geometric series for
\(r/(a+bp)\); it does not assert that the finite polylogarithm
terms have a closed formula or a fixed sign at higher precision.

In the first digit and at \(z\in\mathbb F_p\), the weight is simply
\(\sum_{b=0}^{t-1}z^b\) and \(Q_p(z)=C_p(z-1)-C_p(z)\).
With one inverse table the weights cost \(O(1)\) per residue (at 1
take \(t\)); \(z^t\) can be updated by the generator, so the whole
split angular complement again costs \(O(p)\) word operations.
This is valid for every odd \(n<p\), not just the reflected family,
but only the roots in \(\mathbb F_p\) are included in this sweep.
When \(t\) is a divisor of \(k\), the relative norm from section 2
supplies their complement for this general \(p=rk+1\) as well;
the proof only uses that the split \(n\)-th roots are exactly \(\mu_k\).

For example, at Q3 \(n=117^2,p=18253\), the exact split unit is
13570 and \(R_{\rm out}=7605\). Both are nonsquares, so the actual
local discriminant is square; looking only at the split roots
would give a false witness. At Q3 \(n=333^2,p=147853\), the
split unit 113215 is square and \(R_{\rm out}=4663\) is nonsquare.
Thus the split-only sign can be wrong in either direction even
for the actual harmonic coefficients and with no singular roots
in either part in these two cases.

## 4. Actual partially split signed pair

For \(n=5409^2=29257281\), \(p=39009709=4(n/3)+1\),
let \(k=n/3\). The degree is in Q3 and \(3\mid k\).
Among the split critical roots the complete carry sweep gives only
the residues \(1885497,12850582\), of orders \(9752427\) and \(3250809\).
Their actual stationary digits are \(2296090,36455744\), both
nonzero. The split complement is \(5632196\), so the split unit
including the two digits is \(15285247\).

In the cubic field of conductor 601, the Gaussian coefficient vector
\((-19,9,16)\) has norm of absolute value \(8\) and a single
dyadic zero slot. Here \([3]=1\), and the actual dyadic vector is
\((0,1,1)\) in the order of the conjugate gamma supports. The ratio
\(\beta_2\) has contrast 1. The two active cubic labels are 1 and 0;
their \(\beta_2\) residues are \(17394290,9229227\), of opposite signs.
This is an actual signed odd pair at a partially split above-degree prime.

For the nonsplit roots the three-row norm gives \(R_{\rm out}=14399426\),
a nonzero square modulo \(p\). Thus no extra singular roots occur,
and the full rational valuation is 2. The total normalized resultant
unit is \(36404745\), a nonsquare modulo \(p\); multiplication by
the square \(n\) does not change it. Hence this actual signed
partially split column, like #467's fully split column, is rescued by
its unit. It does not prove that every signed pair is rescued.

## 5. Verification and mathematical scope

Run
- g++ -O3 -std=c++17 -Wall -Wextra Yamamura/Research/check_split_angular_carry.cpp -o /tmp/q3-carry
- /tmp/q3-carry ; /tmp/q3-carry --partial-reference
- python3 Yamamura/Research/check_split_angular_relative.py
- python3 Yamamura/Research/check_split_angular_relative.py --large
- python3 Yamamura/Research/check_split_angular_relative.py --large --resultant
- lake exe cache get ; python3 -m unittest discover -s tests ; python3 scripts/verify.py

The optional large checks use python-flint. The default large path
uses three independent chirp-convolution transforms to evaluate the
residual norm at all eligible \(Y\); the second path forms its reduced
polynomial and computes an exact resultant. Both give the same
\(R_{
m out}\) above.

The standalone C++ checker independently compares carry values
against modular powers and split critical values against direct
harmonic evaluations. The Python checker compares the relative norm
with full-degree exact resultants on actual small harmonic controls,
including Q3 \(n=106929,p=142573\). Its optional large replay is a
reproduction of the full cubic complement, not an enumeration of
all odd-square degrees. The Lean module proves the nilpotent powering
and carry identities and the cubic determinant identity; the
number-field and finite-root product bridge is a paper proof.

See the exact artifact and PR body for the signed column outcomes.
The general remaining obligation is still a pointwise prime
selection or an independent global obstruction to square
discriminants. No new verified finite frontier is claimed.

## Lean verification status

`Yamamura.Research.SplitAngularCarry` compiles under Lean 4.36 and is kernel-checked: carry multiplication `(a+pu)(g+pv) = b+p(k+gu+av)+p²uv` — the exact denominator carry core, square-zero digit products and power linearization, inverse carry corrections, and the cubic multiplication determinant `det(a+bX+cX² mod X³−y)` for the nonsplit angular complement. Registered as graph node `split-angular-carry-input`. Finite-field Fourier-free specialization and the full angular bridge remain unformalized.
