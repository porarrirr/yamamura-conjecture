# An isolated full-band cancellation class with unequal Hasse signs

Research for [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7655511630). The polynomial is the actual constant-one $F_n$, never a shift. Earlier examples of the local pair $(-,+)$ (#695, #809) are not in the single full-band rational two-inverse-pair class. This example rules out a local equal-sign claim for that class; it does not refute the global two-product test or Yamamura.

## Third-digit formula

Let $p$ be odd, $p\nmid n$, $P=p^\nu$, $\nu\ge3$, and let the first three base-$p$ digits of $n$ be $(p-1,t,g)$. If $\eta\ne1$ is a Teichmüller $n$-th root in an unramified local field, write $z=\eta^{P/p^2}$, $y=z^p$, $x=y^p$. Define
$$
  S_j(u)=\sum_{i=1}^j u^i/i,\quad D_j(u)=\sum_{i=1}^j u^i/i^2,\qquad
  A(x)=\sum_{a=0}^{p-2}x^a,\quad C(x)=\sum_{a=0}^{p-2}a x^a.
$$
At a stationary contact $S_{p-1}(x)\equiv0\bmod p$, the analogous sums at $y,z$ also vanish modulo $p$. Then
$$
\begin{aligned}
 PF_n(\eta)\equiv {}&
 S_{p-1}(x)+pA(x)S_{p-1}(y)-p^2C(x)D_{p-1}(y)\\
 &+px^{p-1}S_t(y)+p^2x^{p-1}D_t(y)+p^2x^{p-1}y^t S_g(z)\pmod{p^3}.
\end{aligned}
$$
Discard the constant and all denominators of valuation less than $\nu-2$. The multiples of $P$ give the first term. At valuation $\nu-1$ use $1/(ap+i)\equiv i^{-1}-ap\,i^{-2}\bmod p^2$, for $p-1$ complete blocks and the terminal block $a=p-1$. At valuation $\nu-2$ every complete length-$p$ block vanishes by $S_{p-1}(z)\equiv0\bmod p$; the last tail starts at $x^{p-1}y^t$. In particular the factor $y^t$ cannot be dropped.

Writing $S=S_{p-1}$, $D=D_{p-1}$ and $L(u)=\sum_{1\le j<p}u^j/j^3$, inversion also gives
$$
 S(x)+x^pS(x^{-1})\equiv-pD(x)-p^2L(x)\pmod{p^3},\qquad
 D(x)-x^pD(x^{-1})\equiv-2pL(x)\pmod{p^2}.
$$
Both follow termwise under $j\mapsto p-j$. These formulas do not assert nonvanishing at depth three.

## Complete second-digit obstruction for one class at 83

Suppose the full-band prime 83 has exactly the rational nontrivial contacts
$(9,75,37,31)=(x,1-x,x^{-1},(1-x)^{-1})$.
These are exactly the contacts in every full-band $41^E$: all four roots have order 41; the finite log $S_{82}(X)$ meets $X^{41}-1$ at $1$ and these roots; and all its geometric roots lie in $\mathbb F_{83^{22}}$. A primitive $41^2$-th root has residue degree 41, and higher $41$-power residue degrees are multiples of 41, so none occurs.

Of the 83 second digits, only $t=64$ gives two or more first-angular zeros, with angles $(0,23,33,0)$. At every other digit at least three depths are one; if the full determinant is locally square the total depth is even and all four depths are odd. The twist ratio is then the character of $x(1-x)$, positive because that value has odd order. At $t=64$, the third digit can deepen just the last orbit, and only at $g=8$. At any other third digit the depths are exactly $(2,1,1,2)$, not just unknown depths above one.

## Actual fixed-coefficient anchors

| Strict-Q3 degree $n$ | $\nu$ at 83 | $g$ | regular normalized norm | four leading units | total normalized leading unit | separate local witness |
|---|---:|---:|---:|---|---:|---|
| $(41\cdot95941603)^2$ | 9 | 0 | 49 | $67,23,33,24$ | 51 | 7, no contact, unit 3 |
| $41^{925498}$ | 777783 | 33 | 1 | $71,23,33,14$ | 59 | 19, no contact, unit 10 |

For the resultant computation let $J$ be the monic four-contact polynomial and $B$ the monic form of $S_{82}$ with leading scalar $c$. The regular normalized norm is
$$
 c^{n-1-\deg J}\operatorname{Res}\!\left(B,\frac{X^n-1}{(X-1)J}\right).
$$
It can be evaluated modulo $(X-1)JB$ using the checked period $83(83^{22}-1)$ in its nonzero-root quotient. The formula with $J=1$ checks the separate witnesses.

The normalized depth is six and both total leading units 51 and 59 are squares. The unweighted trace determinant is a square for odd square $n$. Scaling from $PF_n$ to $L_nF_n$ preserves squareclass and both local Hasse signs at a square determinant, since rank $n-1$ is divisible by 8. The two odd-depth split lines give first sign $\chi_{83}(-23\cdot33)=-1$ by the tame Hilbert formula of #693. Twisting by $1-X$ changes it by $\chi_{83}((1-75)(1-37))=-1$. Thus the second sign is $+1$. Both separate units are nonsquares, so neither degree is a counterexample to the conjecture.

The second anchor yields infinitely many actual examples retaining the local square and unequal signs at 83 and a nonsquare at 19. In a progression of even exponents through 925498, $41^E$ retains both finite-field periods modulo the required moduli (on factors coprime to 41 take the multiplicative order; the 41-parts are already saturated). The strict dyadic quartile, three base-83 digits and first base-19 digit persist on arbitrarily small logarithmic returns in the resulting three-dimensional torus. The 83 contacts are rational, so no Frobenius orientation needs preserving.

## Reproduction and limit

Run the Python checker at Yamamura/Research/check_full_band_unequal_signs.py with python-flint 0.9. It checks 64 third-digit comparisons by direct sums, the second and exceptional third digit words, and both anchors. Lean checks the unique second-digit double zero, angular residues at 64, the composite strict-Q3 inequality and the sign arithmetic. The local trace and recurrence arguments are written proofs.

The endpoint-digit restriction of #820 survives, but local square and isolation alone do not force equal signs even in a single full-band two-pair class with the fixed coefficients. A global proof must relate different primes or isolate a rational nonsquare outside the cancellation set. No completeness claim is made for the cancellation support of either anchor.
