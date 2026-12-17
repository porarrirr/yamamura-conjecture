# Mixed conductors and the cost of cancellation at one odd square

[Issue #871](https://github.com/porarrirr/yamamura-conjecture/issues/871) ·
[Lean](../../Yamamura/Research/MixedDivisors.lean) ·
[finite checks](../../Yamamura/Research/check_mixed_divisors.py) ·
[cofactor cut and shared-prime bounds](mixed-cofactor-cut.md)

Fix an odd $m\ge3$ and $n=m^2$. Use the **same** integral polynomial
$A_n=\operatorname{lcm}(1,\ldots,n)(1+\sum_{i=1}^n X^i/i)$ throughout.
Write $D=\{d>1:d\mid n\}$ and
$$
 R_d=\operatorname{Res}(\Phi_d,A_n),\qquad
 R(S)=\prod_{d\in S}R_d,\qquad w(S)=\sum_{d\in S}\varphi(d).
$$

## 1. What a square discriminant would force

Assume the arithmetic input of §2 and the two prime tests of §3 at an
integer $B\ge0$. For every nonempty
$S\subseteq D$ with $w(S)\le B$, the squarefree part of $|R(S)|$ exceeds
$3^B$. If the discriminant is a rational square, then for **each** such $S$
there are positive integers $a,x,y$ with
$$
 a\text{ squarefree},\qquad a>3^B,\qquad
 |R(S)|=a x^2,\qquad |R(D\setminus S)|=a y^2.             \tag{1}
$$
Thus a bound $3^B$ on the product of primes of odd valuation on both sides
of *one* such cut would suffice to prove nonsquareness. It even suffices
to bound the gcd of the two absolute values by $3^B$. The Lean statement
allows natural $x,y$. Both are nonzero by
[the monomial certificate](../../Yamamura/Research/ActualBinaryResultant.lean).

The assertion holds simultaneously for arbitrary mixtures of conductors
with repeated prime factors. Compare [#599](https://github.com/porarrirr/yamamura-conjecture/pull/599)
on square indices, [#926](https://github.com/porarrirr/yamamura-conjecture/pull/926)
on adjacent digits, [#968](https://github.com/porarrirr/yamamura-conjecture/pull/968)
on squarefree indices and [#969](https://github.com/porarrirr/yamamura-conjecture/pull/969)
on prime powers. The concurrent
[#973](https://github.com/porarrirr/yamamura-conjecture/blob/c1aa5fd5988a73d31e6ac2bb842a9304a4aa4f4d/Yamamura/Research/GranvilleConductors.lean)
and [#976](https://github.com/porarrirr/yamamura-conjecture/blob/d034a288b1a6fbe37be8c3dd37c9220d0c8393ad/Yamamura/Research/AtomTransfer.lean)
also prove the auxiliary independence and second-band transfer, respectively.
The standalone Lean implication here uses only indices above six in its
input, computes both scalars explicitly, bounds the height, and goes all
the way to (1). Sections 4–5 quantify how many
actual columns this separates for a **prescribed** root, with no exceptional
set of roots. The sharpness assertion is about what fits under $w(S)\le B$.

## 2. Characteristic primes and the integer atoms

Put $A(d)=\Phi_d(-2)$ for odd $d>1$. These are positive by conjugate pairing.
For $d>3$ apply [Granville, Theorem 1, p. 2](https://arxiv.org/pdf/1212.6306#page=2)
with bases $2,1$ and index $2d>6$. This gives a prime $r$ such that
$$
 v_r(2^{2d}-1)\text{ is odd},\qquad
 r\nmid 2^j-1\quad (0<j<2d).
$$
This precise special case above index six is the external Lean premise
**MersenneInput**. Existence without the odd exponent would be insufficient.

Since $r\nmid 2^d-1$, the odd valuation belongs to $2^d+1$. Now
$$
 2^d+1=3\prod_{\substack{i\mid d\\i>1}}A(i).
$$
Every $A(i)$ divides $2^{2i}-1$, and $r\ne3$, so the **entire** valuation
belongs to $A(d)$. In fact $r$ divides no earlier odd atom, even if its
index does not divide $d$. Also $\operatorname{ord}_r(2)=2d$ and
$\operatorname{ord}_r(-2)=d$. For $d=3$ the atom is 3 and no such primitive
assertion is needed. Taking the largest index proves independence of all
the odd atoms above one in $\mathbb Q^\times/\mathbb Q^{\times2}$.
Finally $A(d)\le3^{\varphi(d)}$ by the product over complex primitive roots.

## 3. From atoms to the actual cut

For $j=1,2$ let $\mathrm{Tests}(n,B,j)$ assert that for each **signed**
nonsquare integer $a$ of absolute value at most $3^B$ there are a prime
$p\ge3$ and $e\ge1$ with $jp^e\le n<(j+1)p^e$ and $a$ nonsquare modulo $p$.
Zero is a square. These two finite statements are parameters of the Lean proof.

In the second band set $q=p^e$, $c=\operatorname{lcm}(1,\ldots,n)/(2q)$.
Only the terms of degrees $q,2q$ survive. Modulo $p$ one gets
$A_n=(cX(X+2))^q$, with $c$ a unit. Multiplicativity of the resultant,
the constant term 1 and even degree of $\Phi_d$, and Frobenius give
$$
 R_d\equiv c^{\varphi(d)} A(d)\pmod p .
$$
The formula includes zero and allows $p\mid d$. Even a degree drop on
the right contributes a factor 1 by monicity on the left. Apply the second
test to $\prod_{d\in S}A(d)$, a nonsquare of size at most $3^B$ by §2.
This proves that $R(S)$ is nonsquare. The testing prime $p$ and the
characteristic prime $r$ of §2 play different roles.

In the first band the reduction is $c' X^q$, with
$c'=\operatorname{lcm}(1,\ldots,n)/q$ a unit. Thus $R(S)$ is a nonzero
square modulo every such $p$. If $R(S)=az^2$ with $|a|\le3^B$, the first
test forces $a$ to be a square, contradicting the second-band conclusion.
This proves the squarefree-part bound, including the possible sign of $R(S)$.
If the discriminant is square, the
[full-product identity](../../Yamamura/Research/TruncatedLogConductorProduct.lean)
makes $R(D)$ square. Removing the square factors of $|R(S)|$ now gives (1).

The Lean declaration **overlap** ends here. It uses the fixed rational
discriminant. Granville's theorem, a uniform source of the two tests, and
the following counting argument are outside the verified implication.
When $S$ consists of all nontrivial divisors of a single $t>2$ dividing $m^2$,
**cofactor_overlap** removes the first of these external inputs. See
[the companion note](mixed-cofactor-cut.md) for its weaker height condition,
the bound on eligible primes through the degree, and the surviving orders.

## 4. Size of a uniformly separable family

Fix $0<\delta\le1/2$ and use the following analytic hypothesis. For all
primitive nonprincipal quadratic characters $\chi$ of conductor $f$ and
each fixed smooth weight $W$ compactly supported in $(0,\infty)$, suppose
$$
 \left|\sum_{\ell\ge1}\Lambda(\ell)\chi(\ell) W(\ell/X)\right|
 \ll_W X^{1-\delta}\log(2f) \qquad (X\ge2).                 \tag{2}
$$
The consequence of quadratic Dirichlet GRH is $\delta=1/2$. For
$\delta=1/32$ one can instead use the zero-free half-plane asserted by
[Cureton–Thorner, Theorem 1.1](https://hexagonmath.org/2610.00200v2),
using $\zeta_K=\zeta L(\cdot,\chi)$ for the corresponding quadratic field,
of either signature. Both uses are external. To see the dependence, in
the smoothed explicit formula the nontrivial zeros contribute
$-\sum_\rho X^\rho\widehat W(\rho)$ with the Mellin transform of $W$.
On the strip $0\le\Re s\le1$ it decays faster than $(1+|\Im s|)^{-3}$,
and the zeros in each unit interval at height $T$ number
$O(\log(2f(2+|T|)))$. The shifted line at $-1/2$, by the functional
equation and absolute convergence at $3/2$, costs
$O_W(X^{-1/2}\log(2f))$. A possible trivial zero at zero costs $O_W(1)$.

Choose a nonnegative, nonzero such weight inside each of $(1/2,1)$ and
$(1/3,1/2)$. Each signed nonsquare $a$ with $|a|\le3^B$ defines a
nonprincipal primitive character of conductor $f\le4|a|$ agreeing with
$(a/p)$ away from $2a$. Without a detecting prime on the support of $W$,
the sum in (2) at $X=n$ would be
$n\int W+o(n)+O_W(\log(2|a|))$, by the ordinary prime number theorem,
discarding higher powers at cost $O_W(\sqrt n\log^2 n)$.
Thus for sufficiently small fixed $c>0$ and large $n$, both tests hold with
$$
 B=\lfloor c m^\beta\rfloor,\qquad \beta=2\delta.
$$
This is uniform in $a$ and uses just $e=1$. No effective threshold is claimed.

Write $m=\prod_{i=1}^k p_i^{a_i}$ and $T=\tau(m^2)$. For **any**
$B\ge1$, put
$$
 K=K(m,B)=\max_{S\subseteq D,\ w(S)\le B}|S|,\qquad
 Z(s)=\prod_{i=1}^k\sum_{j=0}^{2a_i}p_i^{-sj},\qquad
 F=\inf_{s\ge0}\frac{\log Z(s)+s\log B}{1+s}.
$$
The parity matrix $(v_p(R_d)\bmod2)_{p,d}$ has rank at least $K$
under the two tests and the arithmetic input of §2. Deleting any rows
whose primes have product at most $3^B$ preserves this lower bound.
Indeed every nonempty subset of a maximizing set meets the same budget,
and the odd valuations of its product cannot all be deleted by §3.
If the discriminant is square, each nonzero row must have at least two
odd entries. At least $K$ distinct primes outside the deletion must then
have odd valuation in at least two conductors each.

The following **finite** bounds on the budget itself have no analytic
or arithmetic hypotheses:
$$
 \boxed{\quad \frac{e^F}{128k(k+1)}\ \le\ 1+K\ \le\ 2(k+1)e^F .\quad} \tag{3}
$$
Computing $F$ only needs the factorization of the particular root.
The derivative of the quotient has the sign of
$\log B-\log Z(s)+(1+s)(\log Z)'(s)$, a nondecreasing function
by convexity of $\log Z$. This also handles very different prime sizes
and unbounded exponents. At $B=1$ take the limit $s\to\infty$.

There is a sharper worst-case conclusion at $B=\lfloor c m\rfloor$
for any fixed $c>0$. Let $t=\log T$, $L=\log t$, $r=\lfloor t/\log3\rfloor$,
and let $M_r$ be the product of the first $r$ odd primes. Then
$$
 \log(1+K(m,\lfloor cm\rfloor))
 \ge \log(1+K(M_r,\lfloor cM_r\rfloor))
           - O_c\big(r^{7/10}(\log(2r))^2\big) .            \tag{4}
$$
In particular this compares with the same extremal family to *every
fixed order* in $1/L$ as $T\to\infty$. Through order $t/L^3$ it gives
$$
 \log(1+K)\ge
 t-\frac{3\log3}{4}\frac{t}{L^2}
 +\frac{3\log3}{2}\big(\log L-\log\log3-1+o(1)\big)\frac{t}{L^3}. \tag{5}
$$
Equality to the precision shown holds for the $M_r$. The leading loss
in (5) also occurs in [#973](https://github.com/porarrirr/yamamura-conjecture/pull/973).
Here we use the finite estimate (3), a comparison of marginal costs
for arbitrary multiplicities, and the actual distribution of prime sizes
in the odd primorial. No upper bound on the **actual** rank follows from
this sharpness for the budget. There is no claim that the extremal roots
are residual.

## 5. Proofs of the budget bounds

### A finite lower bound by switching one digit at a time

Write $F(s)=(\log Z(s)+s\log B)/(1+s)$.
For the upper bound in (3), include the divisor 1 in an optimal collection.
Every divisor satisfies $d/\varphi(d)\le k+1$, by comparing the ordered
primes to $2,3,\ldots,k+1$. Thus $\sum d\le2(k+1)B$. Hölder applied
to $d^{-s/(1+s)}d^{s/(1+s)}$ gives $1+K\le e^{F(s)}(2(k+1))^{s/(1+s)}$,
also at $s=0$ by inspection.

For the lower bound, draw a divisor with probability $d^{-s}/Z(s)$.
Let $X=\log d$ and $x(s)=(\log B-\log Z(s))/(1+s)$.
All divisors with $X\le x(s)$ fit together. Their number is at most
$e^{F(s)}$ by their individual probabilities, and $F(s)+x(s)=\log B$.
Drop 1 when forming the set of conductors.

If $\Pr_0(X\le x(0))\ge1/2$, we already have $1+K\ge T/2$.
Assume otherwise and $B>1$. Choose $s>0$ so that $x(s)$ is a median of
$X$ under this law. Indeed, take the first $s$ with
$\Pr_s(X\le x(s))\ge1/2$. This set is closed by continuity on the
finite support with the weak inequality. It contains all sufficiently
large $s$ since $x(s)>0$ eventually and the mass at 1 tends to 1.
Approach the first $s$ from below to obtain $\Pr_s(X<x(s))\le1/2$.

Take two independent samples. With probability at least $1/4$ they
straddle $x(s)$ in the specified order, first below or equal and second
above or equal. The prime exponents $J_i$ are independent truncated
geometric variables. Each satisfies
$\Pr_s(sJ_i\log p_i>u)\le e^{-u}$ by translating the upper tail down
by its first exponent. With $u=\log(16k)$ the probability of any of
the $2k$ scaled coordinates exceeding $u$ is at most $1/8$.
Replace the digits of the first sample one by one with those of the
second. Each of the $k+1$ resulting samples, including the endpoints,
has the original distribution. On the straddling event with no oversized
digit, a sample lies in $x(s)-u/s\le X\le x(s)$, since one step changes
$sX$ by at most $u$. By the union bound the interval has mass at least
$1/(8(k+1))$. Each point there has mass at most $e^{u-F(s)}$.
Counting the points gives the lower bound in (3) since $F(s)\ge F$.
For $B=1$ it follows from $F=0$.

### Comparison with the odd primorial

Replacing $B$ by $m$ when $B=\lfloor cm\rfloor\ge1$ changes $F$ by
$O_c(1)$. For $x\ge0$ define
$$
 H_a(x)=\log\left(\frac1{2a+1}\sum_{j=-a}^a e^{jx}\right),\qquad
 g_j=\frac{\log((2j+1)/(2j-1))}{\log3}\quad(j\ge1).
$$
At budget $m$ the numerator in $F(s)$ equals
$t+\sum_i H_{a_i}(s\log p_i)$. Think of increasing an exponent from
$j-1$ to $j$ as adding $g_j$ units to $t/\log3$ at cost
$H_j-H_{j-1}$. The increments of $H$ are nondecreasing since
$$
 H_a(x)=\log\frac{\sinh((a+1/2)x)}{(a+1/2)x}
        -\log\frac{\sinh(x/2)}{x/2}
$$
and the second derivative of $\log(\sinh u/u)$ is
$1/u^2-1/\sinh^2u\ge0$. Use continuity at zero.
Also $H_1(bx)\ge b^2 H_1(x)$ for $0\le b\le1$.
Indeed $H'_1(x)=2\sinh x/(1+2\cosh x)$ is concave on $x\ge0$
since $H'''_1(x)=2\sinh x\,(-7-2\cosh x)/(1+2\cosh x)^3$.
Integrate $H'_1(bx)\ge bH'_1(x)$.

Let $P$ be the largest prime of $M_r$ and $U=H_1(s\log P)$.
The first copies at primes through $P$ are exactly the $r$ marginal
costs of $M_r$, all at most $U$ and of weight one. Each first copy
above $P$ costs at least $U$. Every further copy at a prime
$p\ge P^{7/10}$ costs at least $0.49 U\ge g_j U$, since $g_2<0.49$
and $g_j$ decreases. Even at $p<P^{7/10}$ the incremental cost is
at least $(\log3/\log P)^2 U$, so a discount below $g_j U$ requires
$j=O((\log P)^2)$ by $g_j=O(1/j)$. Thus the total **weight** of the
possibly discounted extra copies is $O(P^{7/10}\log\log(3P))$,
summing the telescoping $g_j$ at each such prime.

As $t/\log3\ge r$, all missing first copies through $P$ are replaced
by at least their weight in other copies. Charge $U$ per replacement
unit except for the possible discounts just counted. Dividing by $1+s$
and using $U/(1+s)\le\log P$ gives a comparison uniform in $s$.
Taking infima, applying (3) to both roots, and using $P\sim r\log r$
and $k\le r$ proves (4).

### The next term

On $M_r$ write $t_r=r\log3$ and $D_r=\frac13\sum_{3\le p\le P}\log^2p$
with the sum over primes. For fixed large $C$ the minimizer for budget
$M_r$ lies in $[0,C/(\log P)^2]$. The numerator $N(s)$ is convex, so
$(1+s)N'(s)-N(s)$ increases from $-t_r$. At the upper endpoint it is
$(2C/3-\log3+o(1))r$ by $H_1'(x)=2x/3+O(x^3)$ and
$D_r\sim r(\log P)^2/3$. Uniformly on that interval,
$$
 F(s)=t_r-t_rs+D_rs^2+O\big(r/(\log P)^4\big)
$$
by $H_1(x)=x^2/3+O(x^4)$. Minimizing gives
$t_r-t_r^2/(4D_r)+O(r/(\log P)^4)$.
The mean of $\log(P/p)$ over the odd primes through $P$ is $1+o(1)$
and its second moment is bounded. Integrate the prime counting function
against $1/x$ and $2\log(P/x)/x$ respectively. Below $\sqrt P$ the
contribution is negligible and above it $\pi(x)\ll x/\log P$, with
the first moment asymptotic from the prime number theorem. Therefore
$$
 3D_r/r=(\log P)^2-2\log P+o(\log P),\qquad
 \log P=L+\log L-\log\log3+o(1).
$$
Now $t_r=t+O(1)$, and both the error in (4) and $\log r$ are $o(t/L^3)$.
Substitution proves (5).

## 6. Checks and the remaining obstruction

Run with Lean 4.36.0, the pinned Mathlib, Python 3.12.16 and SymPy 1.14.0.

~~~sh
lake exe cache get
lake build Yamamura.Research.MixedDivisors
lake env leanchecker --verbose Yamamura.Research.MixedDivisors
python3 Yamamura/Research/check_mixed_divisors.py
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/mixed-audit.json
~~~

The Python control is outside Lean. It compares (3) with the exact
optimum from the sorted totients of *all* nontrivial divisors. We use
the 999 odd roots from 3 to 1,999, plus $3^{40}$, $3^6 5^2 11^3$,
2,627,625 and the product of the odd primes through 19. At each root use
the distinct budgets $1,2,\max(1,\lfloor m/10\rfloor),m,10m,m^2-1,m^2$.
In the 7,007 comparisons $\log(1+K)-F$ ranged from about $-0.99795$
to $0.19598$. At $m=2{,}627{,}625$ and $B=262{,}762$ the exact $K$ is
150, with $e^F$ about 270.34. The one-variable estimates use floating
point and 60 bisection steps. These budgets do not assert prime supply.

It also computes the 4,095 odd atoms from
3 through 8,191 using the exact divisor identity. Of these, 737 have
at least two distinct prime factors in the index with a repeated factor.
For each $d$ it strips every prime dividing $d$ from the atom by repeated
gcd. The remaining part is square exactly at $d=3$. Indeed each prime
left has order $d$ for $-2$ by separability of $X^d-1$ in that characteristic.
The test checks the odd primitive valuation conclusion without factoring
the large atoms. There were 21 indices with nontrivial gcd before stripping.

For $m=3\cdot5^3\cdot7^2\cdot11\cdot13=2\,627\,625$,
$n=6\,904\,413\,140\,625$ lies in the third dyadic quarter. In each band
we test consecutive primes starting just above $n/(j+1)$, using $e=1$.
At $B=10$ the two finite tests each detect all 117,855 signed nonsquares
of absolute value at most 59,049 in the first 16 primes. The last primes
are 3,452,206,570,807 and 2,301,471,047,269 respectively.

A separate rank computation at that same degree tests **all 944 columns**,
including those above this budget. For each second-band prime, instead of
the individual columns take their cumulative products over $1<e\mid d$.
In increasing order of $d$ this is a unitriangular change of basis over
$\mathbb F_2$. By §3 and the divisor identity the cumulative sign is that
of $(2^d+1)/3$. The program checks every sign is nonzero, encodes negative
by 1 and eliminates the rows over $\mathbb F_2$. On the first four rows,
532 entries are compared with products of the integer atoms above.
All primes are below $2^{64}$, within the deterministic range of SymPy's
primality test. Rank reaches 944 at row 945, prime 2,301,471,073,753.
The full product has 479 negative signs, first at 2,301,471,046,933.
This example is **not residual**. It tests the finite identities and full
rank at one root, without testing the asymptotic threshold in §4.

For example, under the input of §4 with $\delta=1/2$, if $m=q^j$ for an
odd prime $q$, the family $q,q^2,\ldots,q^{j-h}$ costs $q^{j-h}-1$.
Any fixed $h$ with $3^{-h}<c$ works when $j>h$. Formula (1) must then
hold for all nonempty subsets of this family if the discriminant is square.
At a prime root $m=q$ the least cost is $q-1$ and the argument with a
small $c$ may give no column at all. Even for large $T$, all the columns
together cost $m^2-1$. Thus (3) cannot be used to infer independence of
the full set. The first missing step is to exclude the common part (1)
for at least one affordable set at a prescribed residual root, or to
supply a different test when there is no such set.
