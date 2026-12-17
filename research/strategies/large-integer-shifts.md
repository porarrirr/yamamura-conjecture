# Integer shifts and full rank at a prescribed odd degree

For [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871)
and [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870).
This is a **paper proof candidate assuming Dirichlet GRH, including RH**.
The elementary primitive prime and product statements in §2 are
[Lean theorems](../../Yamamura/Research/IntegerShiftSigns.lean).
No estimate from GRH has been added to Lean.

## 1. Statement

Use natural logs. Here $X$ measures **degree**, $X\le n\le 1.1X$,
$n$ odd. There are absolute constants $0<\theta<b<1/10$,
$\kappa,c>0$ such that the following holds for all sufficiently large $X$.
Set
$$
 P=(\log X)^{1/(1-b)},\qquad L=\log P,\qquad
 \mathcal Q=\{q\text{ prime}: P^\theta<q\le P^{1-2b}\}.
$$
We can discard any set $E\subset\mathcal Q$ with $\sum_{q\in E}1/q<\kappa$.
Use the **same** polynomial $A_n=\operatorname{lcm}(1,\ldots,n)F_n$ throughout:
$$
 R_d=\operatorname{Res}(\Phi_d,A_n),\qquad
 V_s=\prod_{d\mid s,\ d>1}R_d,\qquad 1<s\mid n.
$$

**Single shift.** If $n=m^2$ and for some integer $t$ with
$2\le |t|\le P^{b/8}$, $|t|\ne3$, we have
$n\equiv t\bmod q$ at each $q\in\mathcal Q\setminus E$, then
$\gg P/L^3$ primes $P<p<2P$ detect this root in the sense of
[OddSquare.Detects](../../Yamamura/Research/OddSquareCriterion.lean).
This gives a nonsquare discriminant and the symmetric group in all
degrees $(mp^j)^2$, $j\ge0$, for each such $p$.

**Several lengths.** Suppose distinct divisors $s_i>1$ of $n$ satisfy
$$
 s_i\equiv\epsilon_i t_i\bmod q\quad(q\in\mathcal Q\setminus E),
 \qquad \epsilon_i\in\{-1,1\},\qquad \sum_i t_i\le P^{b/8}.
 \tag{1}
$$
Here the signs are fixed across $q$ and the $t_i$ are distinct positive
integers of the form $2^{a+1}3^j$ with $a,j\ge0$. Then the columns
$$
 (v_\ell(V_{s_i})\bmod2)_{\ell>c\sqrt X,\ \ell\ \text{prime}}
 \tag{2}
$$
are linearly independent over $\mathbb F_2$. In particular, if the
lengths include $n$, the **full product** has odd valuation at a prime
above $c\sqrt X$. Every nonempty subproduct has a negative Legendre
symbol at $\gg P/L^3$ common-band primes, which may depend on the
subproduct. These small testing primes are units for the product.
The large primes in (2) come from a separate argument.

**Two groups of prime factors.** Let $n=\prod_i r_i^{e_i}$ with
distinct odd primes $r_i$. Split the indices into two ordered lists
$I,J$. Define $U=\prod_{i\in I}(1+e_i)$, $V=\prod_{i\in J}(1+e_i)$.
Within each list put $w_i=\prod_{h\text{ before }i}(1+e_h)$, restarting
at 1 in the second list. Suppose $U,V\le\delta\log\log X$ for a sufficiently
small absolute $\delta>0$ and, outside $E$,
$$
 r_i\equiv
 \begin{cases}
 \pm2^{w_i}\pmod q &i\in I,\\
 \pm6^{w_i}\pmod q &i\in J.
 \end{cases}                                             \tag{3}
$$
Each sign can depend on $i$. Then **all** the $R_d$, $1<d\mid n$,
have rank $\tau(n)-1=UV-1$ above $c\sqrt X$. Both $U$ and $V$ may
grow proportionally to $\log\log X$. The conclusion includes all
prime powers satisfying the hypotheses with $J$ empty.

To see this, for $s=\prod r_i^{f_i}\mid n$ the two sums
$u=\sum_{i\in I}w_if_i$, $v=\sum_{i\in J}w_if_i$ give a bijection
to $[0,U-1]\times[0,V-1]$ in integers by mixed radix. Excluding
$(0,0)$, the labels $2^u6^v$ are distinct by their 2- and 3-adic
valuations. Their sum is at most $2^U6^V\le P^{b/8}$ when
$\delta\log 12<b/8$. Apply (2) and invert the triangular divisor
incidence matrix with diagonal one. For $n=m^2$ odd this implies
the claimed nonsquareness by the
[full-product identity](../../Yamamura/Research/TruncatedLogConductorProduct.lean).

There is also a variant allowing the signs in (3) to vary with
**both** $q$ and $i$. Apply the construction to the factorization of
$m$ with $2\delta\log12<b/8$ and use only lengths $s=d^2$ for
$1<d\mid m$. Their positive labels $4^u36^v$ have sum at most
$4^U36^V$. This gives rank at least $\tau(m)-1$ and still includes
$V_n$. It does not assert full rank of all $R_d$ in this variant.

[PR #944, §6](https://github.com/porarrirr/yamamura-conjecture/blob/df946139b8c5a6eb5abf576ea8f33591c325f211/research/strategies/short-window-binary-rank.md)
treats single shifts to $A\log\log P$ unconditionally. Our range is
a fixed positive power of $\log X$ under GRH, with a different $P$ and
different end points in $\mathcal Q$. We do not sum over all reduced
classes of $2^t+1$.
[PR #929](https://github.com/porarrirr/yamamura-conjecture/blob/47c78beb7bc6b3fd02b265c287da7c38cc22d2db/research/strategies/core-uniform-transfer.md)
constructs a common class for a different family of growing cores.
[PR #961](https://github.com/porarrirr/yamamura-conjecture/blob/598b7d68e9e8a08f4b8302d7f82bd30b40784c9b/research/strategies/scaled-divisor-signs.md)
and [#963](https://github.com/porarrirr/yamamura-conjecture/blob/ff1f648d2d617558d41c5cd9dfaa74b258bcd850/research/strategies/many-factor-grid.md)
bound exceptional sets for simultaneous tests. Here a prescribed
factorization satisfying (3) has **no exceptions**, at the cost of
a strong arithmetic condition on its factors.

## 2. Arithmetic independence of the tests

Write $B_t=2^t+1$ for $t>0$. For $t=2^{a+1}3^j$ there is a
prime $r\ge5$ such that $v_r(B_t)$ is odd and
$\operatorname{ord}_r(2)=2t$.

* If $j=0$, $B_t$ lies strictly between consecutive squares, starting
  with $(2^{t/2})^2$. Choose any prime of odd valuation. Neither 2 nor
  3 divides $B_t$, and the order divides $2t$ but does not divide $t$.
* If $j>0$, write $y=2^{t/3}$. The factor $C=y^2-y+1$ of
  $B_t=(y+1)C$ lies strictly between $(y-1)^2$ and $y^2$.
  Choose a prime $r$ of odd valuation in $C$. Again $r\ge5$.
  If $y^2=1\bmod r$ then $C=0\bmod r$ gives $y=2\bmod r$,
  forcing $r\mid3$. This excludes order dividing $2t/3$.
  Order dividing $t$ is impossible, so it is $2t$ exactly.
  In particular $r\nmid y+1$.

This proves [`primitive`](../../Yamamura/Research/IntegerShiftSigns.lean).
For any nonempty set of distinct positive exponents whose **largest**
element $t$ has that form, the prime for $t$ cannot divide $B_u$
with $0<u<t$, since this would give $2t\mid2u$. Thus the product
has an odd valuation at $r\ge5$. This is `product` in the same file.
It applies to each nonempty subset in (1), even though the $B_{t_i}$
can have large common factors.

For the single shift, $B_{|t|}$ also has a prime $\ge5$ of odd
valuation. Even exponents give a nonsquare prime to 6. For odd
$|t|\ge5$ a square would require two powers of 2 differing by 2
and having product $2^{|t|}$, which forces $|t|=3$. Three times an
odd square is impossible modulo 8. The exceptional exponents 1 and
3 give 3 and 9 respectively.

## 3. The prime supply needed for both assertions

Let $B$ be a positive integer with $\log B\le 2P^{b/8}$ and at
least one prime $r\ge5$ of odd valuation. For either $\sigma=\pm1$,
we will obtain $\gg P/L^3$ primes
$$
 P<p<2P,\quad p\equiv23\bmod24,\quad (B/p)=\sigma,\quad
 v=(p-1)/2\text{ squarefree},\quad q\mid v\Rightarrow
 q\in\mathcal Q\setminus E\quad(q\text{ prime}),
 \tag{4}
$$
in the second band **simultaneously** for every degree in $[X,1.1X]$.
All constants are uniform in $B,E$. Sections 4–6 prove (4).

First deduce §1. At these primes $(2/p)=(3/p)=1$, $2^v=1\bmod p$.
Every integer congruence in (1) holds modulo $v$ by squarefreeness.
For $2p^e\le n<3p^e$ we have $A_n\equiv c_p(Z+Z^2/2)^{p^e}$
modulo $p$, where $c_p=\operatorname{lcm}(1,\ldots,n)/p^e$ is a unit.
Indeed only the terms with indices $p^e,2p^e$ survive.
The resultant with the monic polynomial $G_s=1+Z+\cdots+Z^{s-1}$
commutes with reduction, even if $p\mid s$. Its value on $Z$ is 1
and its value on $Z+2$ is $G_s(-2)$ since $s-1$ is even. Hence
$$
 V_s\equiv c_p^{s-1}\left(2^{1-s}(2^s+1)/3\right)^{p^e}\bmod p .
$$
The symbol for $s_i$ is $(B_{t_i}/p)$, since changing the exponent
sign multiplies $1+2^{t_i}$ by the square $2^{-t_i}$. For each
nonempty subset use (4) once, with $B$ the corresponding product
and $\sigma=-1$. Section 2 and $\log B\le 2\sum t_i$ justify
the hypotheses. There is no need to impose many independent
characters on a single prime. For a single signed shift take
$B=B_{|t|}$ and obtain $(3(1+2^{m^2})/p)=-1$ directly.
The passage to (2) is in §7.

## 4. A uniform character estimate for the common band

Take smooth nonnegative functions $F,\psi$ bounded by 1, compactly
supported in $(1,2)$ and $(-.01,.01)$ respectively, both with positive
integral. Put
$$
 J=\log(X/2.4),\quad w(u)=\sum_{k\in\mathbb Z}\psi(L(u-k)),\quad
 W(x)=F(x/P)w(J/\log x),\quad
 \beta=L^{-1}\int\psi,\quad H=\beta P\int F .
$$
We use $W$ only on the support of $F$. If $W(p)>0$, then for some
positive integer $e$ the number $p^e$ is between $e^{-.02}X/2.4$
and $e^{.02}X/2.4$ (the exponentials here use the natural base).
Thus $2p^e<X$ and $3p^e>1.1X$.

For any Dirichlet character $\xi$ of modulus $Q$ with
$\log Q\le 4P^{b/8}$, under Dirichlet GRH we have
$$
 \sum_p (\log p)\xi(p)W(p)
 ={\bf1}_{\xi\ \mathrm{principal}}H+O_b(P^{1-5b/16}).
 \tag{5}
$$
It is important that this is a **character estimate**. Multiplying
the error by $B$ to pass through individual residue classes would
destroy the conclusion.

Here are details of uniformity. Write $\mathrm e(u)=\exp(2\pi i u)$.
The Fourier coefficients $L^{-1}\widehat\psi(j/L)$ of $w$ have
bounded absolute sum. Their tail past $|j|>P^{b/8}$ is
$O_{b,A}(P^{-A})$ for every fixed $A$. For each remaining mode use
$$
 M_j(s)=\int F(u)\,\mathrm e\big(jJ/\log(Pu)\big)u^{s-1}\,du,
 \qquad T=P^{1-7b/8}.
$$
For $-1/2\le\sigma\le2$, the function $M_j(\sigma+iy)$ and its
$y$ derivative have bounded $L^2(dy)$ norms independent of $j$ by
Plancherel in $\log u$. On $|y|>T$ both are $O_A(|y|^{-A})$.
Indeed on putting $z=\log u$ all positive-order derivatives of the
extra phase $2\pi jJ/(L+z)$ are $O_k(T/L^2)$ on a fixed compact
interval. Integrate by parts with the full phase divided by $|y|$,
whose first derivative is bounded away from zero. On $|y|\le T$
use the unit-interval Sobolev inequality and Cauchy–Schwarz to get
$$
 \sum_{k\in\mathbb Z}\sup_{k\le y\le k+1}
 |M_j(\sigma+iy)|\log(Q(|k|+3))\ll\sqrt T\log(QP).
 \tag{6}
$$

For the primitive character inducing $\xi$, invert the Mellin
transform against $-L'/L$ on the line 2 and move to $-1/2$.
The standard inputs are the functional equation, the local
partial fraction formula for $L'/L$ and $O(\log(Q(|y|+3)))$ zeros
per unit interval with multiplicity. See Davenport,
*Multiplicative Number Theory*, chapters 15–16, and for the last
bound [Bennett–Martin–O'Bryant–Rechnitzer, Theorem 1.1](https://arxiv.org/pdf/2005.02989)
by differencing at heights at least 2. The zeta case uses the
usual Riemann–von Mangoldt estimate. For fixed parameters one can
send the horizontal sides to infinity avoiding the zero ordinates
by $\gg1/\log(Q(|y|+3))$, since the local formula then bounds the
logarithmic derivative by $O(\log^2(Q(|y|+3)))$ there.
On the new line the functional equation and absolute convergence
at $3/2$ bound it by $O(\log(Q(|y|+3)))$.

The pole term is $P M_j(1)$ for the principal character. Any
residue at zero is $O(1)$. By GRH and (6), the zeros contribute
$O(\sqrt{PT}\log(QP))$, and the new line costs
$O(P^{-1/2}\sqrt T\log(QP))$. The total error is
$O_b(P^{1-5b/16})$. For $j\ne0$, $M_j(1)$ is negligible to every
power by integration by parts with parameter $|j|J/L^2$. For $j=0$
we recover $H$ after inserting the Fourier coefficient. Passing
back to $\xi$ costs $O(L\log(2Q))$ at the omitted prime powers.
Removing all proper powers costs $O(\sqrt P L^2)$. This proves (5).

We need a second estimate, for **integers** rather than primes.
For fixed $0<\tau\le1/2$, any class $a\bmod d$ with $d\le P^{1-\tau}$
satisfies, for some $\nu>0$,
$$
 \sum_{x\equiv a\bmod d} W(x)=H/d+O_{\tau,b}(P^{1-\nu}/d).
 \tag{7}
$$
The zero mode follows from summation by parts. For the other modes
let $N=P/d$, $D=|j|J/L^2$ and choose an integer $k>10/\tau$.
On $P<a+dh<2P$ the $k$th derivative with respect to $h$ of
$jJ/\log(a+dh)$ has one sign and magnitude $\asymp_k DN^{-k}$.
The leading coefficient after differentiating in $x$ is
$(-1)^k(k-1)!x^{-k}(\log x)^{-2}$, with relative error $O_k(1/L)$.
By [Heath-Brown, Theorem 1](https://arxiv.org/pdf/1601.04493),
after a sign change if needed and partial summation, the relative
bound for this mode is
$$
 \ll_{k,\varepsilon} N^\varepsilon
 \left((DN^{-k})^{1/(k(k-1))}+N^{-1/(k(k-1))}
                  +D^{-2/(k^2(k-1))}\right).
$$
In the theorem the three absolute bounds are increasing in
the length at fixed derivative size, so this also controls the
partial sums. Here $N\ge P^\tau$ and $P^{1/2}\le D\le P$ for
large $P$. The saving is uniform and summable with the same Fourier
coefficients. When $\tau=1/2$ the main upper bounds from (7) below
can use absolute constants, with the starting point allowed to
depend on $b$.

## 5. Lower sieve with a possibly correlated character

We give the elementary sieve details to keep track of constants.
In any of the uses below the forbidden local probabilities
$g(r)$ are at most $2/r$ for primes $r\ge5$. For independent local
choices let $V(z)=\prod_{5\le r\le z}(1-g(r))$. There are polynomials
in the forbidden indicators bounding the survival indicator from
above and below, supported on squarefree $d\le z^{C_0}$, with
coefficients of absolute value at most $O(1+\log\log(3z))$, and
expected gap at most $V(z)/12$. The constant $C_0$ is absolute.

For completeness use the groups $(z^{2^{-i-1}},z^{2^{-i}}]$ for
$i\ge0$, restricting to $r\ge5$. In group $i$ truncate inclusion and
exclusion at $2(i+c_0)$ for an upper $U_i$ and one order earlier for
a lower $L_i$. Use $\prod_i U_i$ for the upper. Subtract
$\sum_i(U_i-L_i)\prod_{j\ne i}U_j$ for the lower, valid by telescoping
against the exact nonnegative indicators. By Mertens each group has
bounded density sum and survival bounded below absolutely. The
expected gap within it divided by its survival is bounded by
$C M^{2(i+c_0)}/(2(i+c_0))!$ for absolute $C,M$. Take $c_0$ so large
that the sum of these bounds times the exponential of the sum is
at most $1/12$. Products of the independent expectations then give
the stated gap. We can take $C_0=\sum_i 2(i+c_0)2^{-i}$.

Put $z=P^\theta$, with $\theta C_0<b/16$. Work in $p\equiv23\bmod24$
and forbid $p\equiv1\bmod r$ for $5\le r\le z$. On the reduced classes
$g(r)=1/(r-1)$ and $V(z)\asymp1/(\theta L)$ with absolute constants.
Here $v$ is already prime to 6. Let $\chi_B$ be the quadratic
character with value $(B/p)$ away from $2B$, using the fundamental
discriminant of the squarefree part. Its conductor divides $4B$.

In the uniform model on reduced classes with $p\equiv23\bmod24$,
conditionally on survival the mean of $\chi_B$ has absolute value at
most $1/3$. Indeed at a prime $r\ge5$ of odd valuation in $B$, the
nontrivial local character has mean zero if $r>z$, and mean
$-1/(r-2)$ otherwise, since the class 1 was deleted. The other
coordinates are independent by CRT. This gives joint probability
at least $V(z)/3$ for survival and either prescribed sign. Multiplying
the lower polynomial by $(1+\sigma\chi_B)/2$ loses at most the
**unsigned** expected gap $V(z)/12$.

To transfer each monomial, use the fixed class modulo $24d$
given by $23\bmod24$, $1\bmod d$. Expand its indicator in characters
modulo $24d$, with absolute coefficient sum 1. Multiplication by
the sign weight gives the same bound for the new coefficient sum,
and moduli dividing $96dB$. The principal terms of (5) give exactly
the above CRT averages times $H/\varphi(24)$, including cases where
$d$ and $B$ share factors. This follows by averaging the character
expansion over the units modulo the common modulus. The actual primes
dividing $B$ can be removed from each monomial at cost $O(\log B)$.
The total error is
$$
 \ll_b (1+\log\log P)P^{b/16} P^{1-5b/16}=o(P/L^2).
$$
Since $\log p\le 2L$, we obtain a lower bound for the sum of $W(p)$
over surviving primes with the prescribed sign of
$$
 c_1\,\frac{\beta P}{\theta L^2},\qquad c_1>0\ \text{absolute}.
 \tag{8}
$$
We do not assume that the character is independent of divisibility
by the small primes.

## 6. The two cutoffs and the omitted primes

After (8), nonsquarefree $v$ cost $O(P/z+\sqrt P)$ by summing
$O(P/q^2+1)$ for $z<q\le\sqrt P$. To handle the upper cutoff we
cannot discard just the primes $v$. We must allow a cofactor.

For an integer $h\ge1$, take the class $p\equiv1\bmod 2h$ and
exclude $0,1\bmod r$ for $5\le r\le P^\xi$ with $r\nmid2h$.
Use (7) and the upper polynomial with $g(r)=2/r$.
Whenever $2hP^{C_0\xi}\le P^{1-\tau}$ this gives total weight
$$
 \ll \frac{\beta P}{h\,\xi^2 L^2}
   \prod_{\substack{r\mid h\\ r\ge5\ \mathrm{prime}}}(1-2/r)^{-1}.
 \tag{9}
$$
Indeed the main product follows from Mertens, and the error is
$O_{\tau,b}((1+\log\log P)P^{1-\nu}L^2/h)$ by summing
$2^{\omega(d)}/d$ over the sieve moduli. For fixed positive
parameters the implied main bound is absolute once $P$ is large enough.

If $v=hq$ with $q>P^{1-2b}$ prime then $h<P^{2b}$ and all factors
of $h$ exceed $z$. In (9) use $\tau=1/2$ and a fixed
$0<\xi<1/(4C_0)$ independent of $b,\theta$. Here $p,q$ are prime
and larger than the sieve limit, so both exclusions hold. The sum
over $h$ of the factor after $\beta P/(\xi^2L^2)$ is at most
$$
 \prod_{z<r\le P^{2b}}\left(1+\frac{(1-2/r)^{-1}}{r-1}\right)
 \ll \frac{2b}{\theta}
$$
by Mertens over primes $r$. The loss relative to (8) is $O(b)$
with an absolute constant. Choose $b$ sufficiently small, then
$\theta$ satisfying §5, so this is below $1/4$.

Finally for any $q\in E$ use (9) with $h=q$, $\tau=b$ and
$0<\xi<\min(\theta,b/(2C_0))$. Now $v$ is rough, so the exclusions
still hold at each sieving prime. Since $q>P^\theta$ the product
in (9) is bounded. The total cost is
$\ll_{b,\theta}\kappa\beta P/L^2$. Choose $\kappa$ sufficiently small
last. This leaves a positive proportion of (8) and proves (4)
because $W\le1$.

## 7. Deleting the small primes

The following argument uses the first-band test as in the smooth
GRH approach of [#287](https://github.com/porarrirr/yamamura-conjecture/blob/62d8ba13de959c56b3bcce3a8578c16602b2da99/research/strategies/smooth-grh-cyclotomic-escape.md).
Take any nonsquare product of the $V_s$ at the same degree.
For every prime $.6X<p<.9X$, $p<n<2p$ and
$A_n\equiv c_p Z^p\bmod p$ with $c_p$ a unit. Thus each $R_d$
is a nonzero square modulo $p$ by the monic resultant, even degree
and constant term one of $\Phi_d$. All $R_d$ are nonzero and positive
by this nonvanishing and conjugate pairing of the primitive roots.
Write $D>1$ for the positive squarefree part of the product. Then
$(D/p)=1$ throughout this interval.

Use a fixed nonnegative smooth bump $f$ of positive integral supported
in $(.6,.9)$. The fixed-weight version of §4, with the zero mode only
and no restriction on conductor, gives under GRH
$$
 \left|\sum_p (\log p) f(p/X)(D/p)\right|
 \ll_f \sqrt X\log(4DX).
$$
Indeed the character of conductor at most $4D$ is nonprincipal,
the Mellin transform has rapid decay independent of $D$, and higher
powers of primes cost $O_f(\sqrt X)$ by Chebyshev's estimate.
The left side equals the unsigned sum, asymptotic to $X\int f$.
Consequently $\log D\ge c_2\sqrt X$ uniformly in the product.
Deleting any rows with $\sum_{\ell\ \mathrm{deleted}}\log\ell<c_2\sqrt X$
therefore preserves the independence. Chebyshev's estimate includes
all $\ell\le c\sqrt X$ for some absolute $c>0$. This proves (2).

## 8. Realization and the obstruction to universal coverage

Set $M=\prod_{q\in\mathcal Q}q$, so
$\log M\ll P^{1-2b}=o(\log X/(\log\log X)^2)$.
For any nonempty exponent pattern in (3), $A=\sum e_i\le UV-1$.
Put $Y=X^{1/A}$ and choose each $r_i$ in
$(Y,(1+.01/A)Y)$ in its prescribed reduced class modulo $M$.
These are reduced since all $q$ exceed 3. The product has the
required size because $(1+.01/A)^A<1.1$.

To check abundance uniformly, insert a smooth nonnegative bump
$f_A(x/Y)$ in this interval obtained by scaling a fixed bump in
$(0,.01)$ by $A$ about 1. The principal term for a reduced class
is $\asymp Y/(A\varphi(M))$. The error is
$O((1+A)^3\sqrt Y\log(2MY))$ by the same Mellin shift as §4 with
three integrations by parts, averaging the characters modulo $M$.
Omitted prime powers cost $O(\log(2M)\log Y+\sqrt Y)$.
Because $\log M=o(\log Y)$ this gives $Y^{1-o(1)}$ primes per class,
enough to keep all factors distinct. Both lists can have divisor
counts of order $\log\log X$ even with all $e_i$ even, for example
by taking one sufficiently large even exponent in each list.
Taking $X=(8/5)2^j$ puts these constructed degrees in the strict
third quarter since their actual upper bound is $e^{.01}X$.
A single list of length one with $e_1=2$ gives prime roots.

There is a genuine limitation even with all the increasing shifts
in §1. Use the same construction with all $r_i\equiv1\bmod M$ instead.
Then every $s\mid n$ is $1\bmod M$. For every allowed signed shift
$t$, $0<|t-1|\le P^{b/8}+1$ has only $O_{b,\theta}(1)$ prime divisors
above $P^\theta$. The omitted mass needed is at least
$\log((1-2b)/\theta)-o(1)$ by Mertens. Shrink $\kappa$ below half
that limit. Thus an entire realizable family misses every such
criterion. This is an obstruction to uniform coverage by these
shifts alone. It gives no example of a square discriminant or even
of a residual root. For a prescribed residual root we still need a
witness which survives cancellation in $V_n$ without (1).

## 9. Reproducible finite check

Run `python3 Yamamura/Research/check_large_integer_shifts.py` with
Python 3.12.16 (standard library only), and
`lake build Yamamura.Research.IntegerShiftSigns` with Lean 4.36.0.
The script first checks the primitive odd-valuation property at
all 14 even 3-smooth labels through 90. It then constructs a specific
$n=r^2s^2$ in the strict third quarter with 2,561 bits. The script
takes the least candidates in the displayed progressions that pass
a Proth test with base 7. Both are primes by the order argument in
the code. For the eight test primes the least common multiple of
the odd periods has 112 bits, and $r,s$ have residues $2,-6$ modulo
that number.

The primes in increasing order are $46703,46727,49919,53279,57047,
61007,65327,75239$. The script verifies primality and the actual band
exponents $165,165,164,163,162,161,160,158$. It evaluates the reduced
resultants of §3 at the actual lengths, checks the prescribed labels,
and inverts the divisor incidence matrix over $\mathbb F_2$.
Index bits in lexicographic order of $(i,j)\in\{0,1,2\}^2$ other
than $(0,0)$, with the first bit least significant. A 1 means a
negative symbol on $R_{r^i s^j}$. The eight rows as integers are
$$
 230,\ 86,\ 186,\ 139,\ 21,\ 220,\ 60,\ 227.
$$
All 255 nonempty subproducts have a negative test, including five
negative tests for the full product. This exact example uses no GRH.
It is outside the residual set. The computation checks the finite
congruence and rank claims, without testing a proposed numerical
threshold in the asymptotic sieve.
