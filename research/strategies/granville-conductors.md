# Rank for all divisor shapes at a prescribed odd square

This addresses [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
Write $n=m^2$ for an odd square, $L_n=\mathrm{lcm}(1,\ldots,n)$ and
$R_d=\mathrm{Res}(\Phi_d,L_n F_n)$ for $1<d\mid n$.
The columns are $(v_p(R_d)\bmod 2)_p$. Their product in the integers
is the full conductor product. All columns use the same polynomial.

For **every** prescribed such degree, under the analytic input below
with $\delta=1/2$, the rank is at least $\tau(n)^{1-o(1)}$ as
$\tau(n)\to\infty$. This holds even keeping only primes above
$c'\sqrt n$. When $k=\omega(m)\to\infty$ one may keep just primes
above $m\exp(\gamma k)$ for any fixed
$0<\gamma<(5/3)\log 2-\log 3$. The proof below gives the second term
in the logarithm of the bound. It also treats smaller $\delta$, e.g.
an exponent $0.216176\ldots$ on $\tau(n)$ for $\delta=1/32$.
The sharpness statement is about the method's cost constraint.

If the full product is square, there must be at least this many
**different** retained primes with odd valuations in at least two
conductors each. Indeed independent columns require at least as many
nonzero rows, and a row with one odd valuation contradicts squareness.
This leaves open whether all those rows can have even weight. It does
not settle the case of bounded $\tau(n)$, in particular prime roots.

## The auxiliary integers

[Granville, Theorem 1, p. 2](https://dms.umontreal.ca/~andrew/PDF/PrimitivePrimeFactors.pdf#page=2)
applied to $r=2,s=1$ gives a characteristic prime of odd valuation
in $2^h-1$ for every $h>1$ except 6. The hypotheses hold since
$\gcd(2,1)=1$ and $2\parallel 2\cdot1$, and $2+1$ is nonsquare.
Characteristic means the prime divides no earlier positive-index term.

Take $h=2d$ for **any** odd $d>3$. Factor
$$
2^{2d}-1=(2^d-1)(2^d+1),\qquad
2^d+1=\prod_{i\mid d}|\Phi_i(-2)|.
$$
The characteristic prime misses the first factor and all atoms of
smaller odd index $i$ because they divide $2^{2i}-1$. Its valuation
in $A_d=\Phi_d(-2)$ is therefore odd. The maximum index in any
nonempty finite set of distinct odd indices above one now gives a
prime of odd valuation in the product of their atoms. If the maximum
is 3, use $A_3=3$ directly. All these atoms are positive by complex
conjugation. Compare [#968](https://github.com/porarrirr/yamamura-conjecture/pull/968),
whose elementary Lean proof requires squarefree indices, and
[#969](https://github.com/porarrirr/yamamura-conjecture/pull/969), which
uses a descent for certain prime-power labels. The published result
covers mixed indices with repetitions.

[GranvilleConductors.lean](../../Yamamura/Research/GranvilleConductors.lean)
uses the external statement as a proposition `RepunitInput` passed
to `private_prime` and `independent`. It proves the implication up
to nonsquareness in the naturals. For a natural number, this also
rules out a rational square by reducing the fraction. Granville's
theorem itself and the rest of this note are outside that proof.

## Transfer and size of the surviving squarefree part

The analytic hypothesis for fixed $0<\delta\le1/2$ is the uniform estimate
$$
\sum_{N\mathfrak a\le x}\Lambda_E(\mathfrak a)(x-N\mathfrak a)
= x^2/2+O_\delta(x^{2-\delta}\log(3|\Delta_E|))
$$
for $x\ge2$ and $E=\mathbb Q$ or any real quadratic field.
For $\delta=1/2$ this follows on RH and quadratic Dirichlet GRH by
[Grenié and Molteni, Theorem 1.1](https://arxiv.org/pdf/1312.4465#page=3)
and quadratic zeta factorization. We leave the estimate explicit
also at $1/32$, the exponent suggested by the
[Cureton–Thorner zero-free region](https://hexagonmath.org/2610.00200v2).
No analytic theorem is added as a Lean axiom.

For sufficiently large $n$, any nonsquare integer $D>0$ with
$\log D\le c_0 n^\delta$ has a prime with $(D/p)=-1$ in each of
$(n/3,n/2)$ and $(3n/4,9n/10)$, with $c_0>0$ sufficiently small.
Indeed take the second difference of the estimate at the endpoints
and midpoint of the interval and divide by $n$. This weights each
term by a nonnegative tent in $N\mathfrak a/n$, of slopes $1,-1$,
with main term $n$ times its fixed positive area. For $\mathbb Q$
prime powers beyond the first cost $O(\sqrt n\log^2 n)$.
If there is no such prime, every rational prime in the interval
away from $2D$ splits in $\mathbb Q(\sqrt D)$. This gives at least
twice the rational prime main term up to $o(n)+O(\log(2D))$ in the
ideal sum. The discriminant has magnitude at most $4D$ so the upper
bound contradicts this for sufficiently small $c_0$.

Following the local argument of [#968 §2](https://github.com/porarrirr/yamamura-conjecture/blob/0e843d166117c7636e464504de569a66a5f903f1/research/strategies/squarefree-cyclotomic-reciprocity.md),
let $S$ be any nonempty set of our indices with
$\sum_{d\in S}\varphi(d)\le c n^\delta$, $c\log 3\le c_0$.
The nonsquare $D=\prod_{d\in S} A_d$ has $\log D\le c_0 n^\delta$
by the complex root product. In the first interval only terms $p,2p$
survive in $L_n F_n$ modulo $p$, giving a nonzero scalar times
$(X(X+2))^p$. Since $\Phi_d$ is monic of even degree with constant
term 1, its resultant has the character of $A_d$ there. This follows
by multiplicativity and evaluation at $0,-2$, including zero values.
The prime furnished above proves $\prod_{d\in S}R_d$ nonsquare.
In the second interval only the term at $p$ survives, hence all $R_d$
are square units. The squarefree part of their selected product must
therefore exceed $\exp(c_0 n^\delta)$ by the same prime test applied
to that part. Thus deleting any rows of total log-prime weight at
most $c_0 n^\delta$ preserves independence for any family within
budget. By the elementary Chebyshev bound this permits deletion
up to $c'n^\delta$ for sufficiently small $c'>0$.

## Sharp size of a collection within the totient budget

Let $n=m^2$ be an odd square. For fixed $c>0$ and $0<\delta\le 1/2$ let
$B(n)$ be the maximum size of a set of divisors $d>1$ of $n$ with
$\sum_d\varphi(d)\le c n^\delta$. Put
$$
T=\tau(n),\qquad K=\log T,\qquad J=\log K,\qquad N=\log n .
$$
All logarithms are natural. Take $T\to\infty$ with no restrictions on
the prime powers of $m$.

For an integer $a\ge 1$, write $H_a(x)$ for the maximum entropy
$-\sum_{j=0}^a P_j\log P_j$ of a probability distribution on
$0,\ldots,a$ of mean $ax$. Let $\alpha=H_2(\delta)/\log 3$. Uniformly
in the odd square $n$ we have
$$
\begin{aligned}
\log B(n)&\ge \alpha K-
 \left(\frac{\alpha H_2'(\delta)}{2}+o(1)\right)\frac{K}{J}
 &&(0<\delta<1/2),\\
\log B(n)&\ge K-
 \left(\frac{3\log 3}{4}+o(1)\right)\frac{K}{J^2}
 &&(\delta=1/2).
\end{aligned}
$$
Both bounds hold with equality up to the indicated errors when $m$
is the product of the first $k$ odd primes, $k\to\infty$.
The sharpness concerns the number of columns certified by one
totient budget. The actual rank can be larger.

### An entropy comparison for different exponents

For $0<x\le 1/2$ we have
$$
H_a(x)=\min_{s\ge0}\left(sx+\log Z_a(s)\right),
\qquad Z_a(s)=\sum_{j=0}^a e^{-sj/a}.
$$
The entropy-maximizing distribution at the minimizing $s$ has probabilities $e^{-sj/a}/Z_a(s)$.
Indeed the mean of $j/a$ decreases continuously from $1/2$ to zero
as $s$ increases, with derivative equal to minus its variance.
At the required mean, subtracting any competing entropy from this
one gives a nonnegative relative entropy, by $\log u\le u-1$.
Consequently $H_a'(x)=s$ and $H_a''(x)$ is minus the reciprocal
variance at the optimum, with left derivatives at $1/2$. In particular
$$
H_2(1/2-h)=\log 3-3h^2+O(h^3)
$$
by the uniform variance $1/6$ and smoothness of the inverse mean near $s=0$.

We claim that $H_a(x)/\log(a+1)$ is nondecreasing in $a$. Write
$r=a+1$, $v=\log r$ and $s=tv$. It suffices to compare
$\log Z_a(tv)/v$ for fixed $t>0$, since at zero the ratio is one.
Set $b=tv/(r-1)$ and $u=rb$. A geometric sum gives
$$
\frac{\log Z_a(tv)}v=1-\frac t2+\frac{G(u)-G(b)}v,
\qquad G(y)=\log\frac{\sinh(y/2)}{y/2}.
$$
The last quotient is the expectation of
$D(y)=yG'(y)=(y/2)\coth(y/2)-1$ under the probability density
$1/(vy)$ on $[b,u]$. The mean of $y$ is $(u-b)/v=t$.
Moreover $D>0$ and $D''(y)=D(y)/(2\sinh^2(y/2))>0$.
As $r$ increases, $b$ decreases and $u$ increases, by differentiation.
The new density minus the old one is negative inside the old interval
and nonnegative outside it. Subtract from $D$ its secant line across
the old interval. This leaves the difference of expectations unchanged
by equality of mass and mean, and the integrand in that difference
is now nonnegative by convexity. This proves the comparison.

### A uniform lower bound

Write $n=\prod_{i=1}^k p_i^{a_i}$ with positive even $a_i$.
We first record
$$
N\ge (2/\log 3-o(1))KJ .
$$
It suffices to consider $N\le 3KJ$. The primes $p_i\le K/J^3$
contribute $O((K/J^3)\log(1+N/\log 2))=o(K)$ to
$K=\sum_i\log(a_i+1)$. On the remaining primes use
$\log p_i>J-3\log J$ and $\log(a_i+1)\le a_i(\log 3)/2$.

Choose a constant $C>0$ with $e^{-C}\le c$ and set
$$
x=\delta-\frac{\alpha K+C}{N}-J^{-2}.
$$
For large $K$ we have $x>\delta/2$. Draw the exponents $e_i$ of
$d=\prod_i p_i^{e_i}$ independently from the maximizing distributions
for $H_{a_i}(x)$. Thus $\mathbb E\log d=xN$. Markov's inequality gives
$$
\Pr(\log d\le\delta N-\alpha K-C)
\ge \frac{J^{-2}}{x+J^{-2}}\ge \frac{1}{\delta J^2}.
$$
The information $I=-\log \Pr(d)$ of the sampled outcome is a sum
of independent variables, each with range of length $s_i=H_{a_i}'(x)$.
Here $s_i\le 1/x$, since truncating a geometric distribution gives
$a_i x\le (e^{s_i/a_i}-1)^{-1}\le a_i/s_i$. Hence
$\operatorname{Var}I=O_\delta(k)=O_\delta(K)$.
Chebyshev's inequality shows that the additional condition
$I\ge\sum_i H_{a_i}(x)-K^{2/3}$ loses probability $O_\delta(K^{-1/3})$.
The number of outcomes meeting both conditions is at least
$$
\frac{1}{2\delta J^2}\exp\left(\frac{K H_2(x)}{\log 3}-K^{2/3}\right),
$$
using the comparison and $a_i\ge 2$. Discard $d=1$ and retain at most
$\lfloor e^{\alpha K}\rfloor$ outcomes. Each costs at most
$\varphi(d)\le d\le n^\delta e^{-\alpha K-C}$, so the budget holds.
Since $H_2(x)\le H_2(\delta)$, this gives
$$
\log B(n)\ge \frac{K H_2(x)}{\log 3}-O_\delta(K^{2/3}).
$$
Finally $0<\delta-x\le (\alpha\log 3/2+o(1))/J$. Taylor expansion
at $\delta$ gives the two asserted lower bounds.

### Matching upper bounds on odd primorial squares

Let $p_i$ now be the $i$-th odd prime and take every $a_i=2$.
We have $K=k\log 3$ and, for $\ell_i=\log p_i$,
$$
L=\frac1k\sum_i\ell_i=\log k+\log\log k+O(1)\sim J,
\qquad N=2kL,\qquad \sum_i(\ell_i-L)^2=O(k).
$$
Indeed the Chebyshev bounds $p_i\asymp i\log(2i)$ give
$\ell_k-\ell_i=O(1+\log(k/i))$, whose squares sum to $O(k)$
by integral comparison.

Set $A=\alpha K-K/\sqrt J$. In a collection within budget, the number
of $d>n^\delta e^{-A}$ is at most $c(k+1)e^A$, since
$d/\varphi(d)\le\prod_{i=1}^k(1+1/i)=k+1$.
For the remaining divisors put $y=\delta-A/N$ and
$t=H_2'(y)/(2L)$. Their count is at most
$$
e^{tyN}\prod_i(1+e^{-t\ell_i}+e^{-2t\ell_i}).
$$
The logarithm of this bound is $kH_2(y)+O(kt^2)$.
Indeed $z\mapsto\log(1+e^{-z}+e^{-2z})$ has bounded second
derivative, the variance of a variable in $[0,2]$. Expand at $tL$
and sum. The linear terms cancel, and the constant terms together
with $tyN$ give $kH_2(y)$ by the minimizing formula.

Now $\delta-y=(\alpha\log 3/2+o(1))/J$. We have $t=O_\delta(J^{-1})$
for $\delta<1/2$ and $t=O(J^{-2})$ for $\delta=1/2$.
Taylor expansion gives the same two terms as in the lower bounds.
The count $c(k+1)e^A$ is negligible in either case.

One may also impose the strict third-quarter condition on this
sharpness example. Multiply each $m$ by $3^j$ with $j\ge0$ bounded
independently of $k$. The rotation by $\log_2 9$ is irrational,
so the inverse translates of
$(\log_2(3/2),\log_2(7/4))$ by its nonnegative iterates cover
the circle. Compactness gives a finite subcover. The resulting
changes in $K,N$ are bounded, and each divisor of the new square
has the form $3^h d$ for a divisor $d$ of the old square and
$0\le h\le 2j$. Thus the small-divisor count changes by at most
a bounded factor at the same threshold, and the upper-bound argument
applies with $O(1)$ changes to the logarithmic threshold.
This construction gives no guarantee that the roots evade all
second-band tests.

## Retaining only primes well above the root

Here $\delta=1/2$ and $k=\omega(m)\to\infty$. Fix integer caps $A\ge2$,
$L\ge1$. Put
$$
 r_i=2^{-\min(L,v_2(p_i-1))},\quad b_i=\min(a_i,A),\quad
 \rho_i=b_i/(1+b_i),\quad
 \lambda_i=\log\frac{\rho_i(1-r_i)}{r_i(1-\rho_i)},\quad
 E=\sum_i D(\rho_i\Vert r_i),
$$
where $D(x\Vert y)=x\log(x/y)+(1-x)\log((1-x)/(1-y))$.
For each fixed sufficiently small $\epsilon>0$ the same lower bound
on rank, including the second term, holds on retaining only primes above
$$
Y=m\exp(E-2\epsilon k).
$$
Indeed $D(\rho_i\Vert r_i)\ge D(2/3\Vert 1/2)=(5/3)\log2-\log3$.
This proves the universal cutoff stated at the start. Higher powers
of two dividing $p_i-1$ may increase it.

First choose the divisors in the lower bound to satisfy
$$
 \sum_{i:p_i\mid d}\lambda_i\ \ge\ \sum_i\rho_i\lambda_i-\epsilon k. \tag{1}
$$
When $k\ge J^2$, use the same random divisors as before. Uniformly
$s_i=O(1/J)$, since for $0\le s\le1$ the variance of the tilted
$j/a_i$ is at least $e^{-2}/12$. Indeed each probability is at least
$e^{-1}$ times its uniform counterpart, so compare two independent
copies using half the mean squared difference. The uniform variance
is $(a_i+2)/(12a_i)$. Integrating the derivative of the mean first
ensures $s_i<1$ for large $J$, then gives the asserted bound.
Consequently $\Pr(p_i\mid d)\ge1-e^{s_i}/(a_i+1)\ge\rho_i-O(1/J)$.
Since the positive weights have a fixed upper bound, Hoeffding's
inequality discards at most $\exp(-\Omega_{A,L,\epsilon}(k))=o(J^{-2})$
of the probability mass for failure of (1).

If $k<J^2$, choose $e_i=1$ for $a_i=2$ and
$1\le e_i\le\lfloor a_i/4\rfloor$ otherwise.
Every divisor has all prime factors. There are at least $T/7^k$
choices, with log count $K-o(K/J^2)$. The largest $a_i$ is at least
$\exp(K/k)-1$, so $\log(m/d)\ge(\log3)(\exp(K/k)-1)/4$ for large $K$.
Even the sum of all these costs is $o(m)$.

Now let a prime $p\nmid n$ have an odd valuation in a selected $R_d$.
The polynomial $\Phi_d$ mod $p$ is squarefree, and the common degree
of its irreducible factors is $f=\mathrm{ord}_d(p)$. Each lifts to
an unramified extension of degree $f$ by Hensel's lemma. The norm
of the value at its lifted root has valuation divisible by $f$, so
$f$ is odd. For every $p_i\mid d$, the residue of $p$ therefore
belongs to the subgroup of index $1/r_i$ in the cyclic unit group
modulo $p_i$. Let $I_i$ indicate this membership.

Drop the largest $p_i$ and set $Q$ to the product of the rest.
We have $Q\le m^{1-1/k}$. On uniform units modulo $Q$ the remaining
indicators are independent Bernoulli variables with means $r_i$.
By (1) their weighted sum is at least
$\sum_i\rho_i\lambda_i-\epsilon k-O_{A,L}(1)$ on eligible classes.
Apply Markov to the exponential of this sum. Using
$\rho_i\lambda_i-\log(1-r_i+r_i e^{\lambda_i})=D(\rho_i\Vert r_i)$
bounds the fraction of eligible classes by
$\exp(-E+\epsilon k+O_{A,L}(1))$. This counts the union for **all**
selected columns at once. By the classical Brun–Titchmarsh bound
$\pi(Y;Q,a)\le 2Y/(\varphi(Q)\log(Y/Q))$ for each reduced class,
the total log weight of possible support primes through $Y$ is
$$
 \le \log n+ O_{A,L}\left(
 \frac{Y\log Y}{\log(Y/Q)}\exp(-E+\epsilon k)\right)
 =o(m),
$$
where $p\mid n$ were included separately and the logarithm ratio is
at most $k$. This fits the deletion allowance. The argument restricts
primes of **odd** valuation. A prime dividing a resultant to even
order need not obey the same restrictions.

## Reproduction

Run from the repository root with Lean 4.36.0 and the pinned Mathlib,
and separately with CPython 3.12.16 and SymPy 1.14.0.

```sh
lake build Yamamura.Research.GranvilleConductors
lake env leanchecker --verbose Yamamura.Research.GranvilleConductors
python3 Yamamura/Research/check_granville_rank.py
python3 scripts/verify.py --report .lake/granville.json
```

* The script checks $2^d+1$ for all 249 odd $3\le d\le499$.
  For all 248 indices above 3, including 34 mixed indices with a
  repeated prime, it strips all common factors with the maximal
  proper-divisor terms until coprime and checks that the remainder
  is nonsquare. Each smaller order divides $2d/q$ for some prime
  $q\mid d$ since the order divides $2d$ and does not divide $d$.
  It also verifies 48 individual primes for $5\le d\le99$ odd.
* For $m=5,7,9,15$, all $1<d\mid m^2$ up to 81, and all second-band
  primes $p\ge5$ with exponent one, 76 reductions are compared to
  literal integer resultants.
* At $m=7\,402\,395$, $n=54\,795\,451\,736\,025$ in the third quarter,
  the cheapest 480 columns cost 7,383,264 in total, including 367
  with a repeated factor in the index. We use the illustrative budget
  $m$, with no assumption on the asymptotic constant. On the first
  500 primes above $n/3$, all below $n/2$, the script inverts the
  divisor sums of the signs of $(2^d+1)/3$ by successive differences
  along each prime, in descending order. These are unit tests in the
  residue fields. Adjoining the full product gives rank 481, with 264
  negative tests on that last column. This root is outside the residual
  set. The finite checks do not establish a uniform threshold.
