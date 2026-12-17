# Which conductors can cancel the prime columns at a product of two nearby primes?

Mathematical research for [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
[Finite Lean statements](../../Yamamura/Research/PrimeSquareCrossings.lean) ·
[integer checks](../../Yamamura/Research/check_prime_square_crossings.py).

## 1. A bound for actual intersections

Let $r<s<2r$ be odd primes, $m=rs$, $n=m^2$. Keep the constant term one in
$A_n=L_n(1+H_n)$, where $L_n=\mathrm{lcm}(1,\ldots,n)$ and
$H_j(X)=\sum_{i=1}^j X^i/i$. Write $R_d=\mathrm{Res}(\Phi_d,A_n)$.
For $e,t\in\{r,s\}$ count the union
$$
 C(e,t)=\{x\le n:\ x\text{ prime},\ x\mid R_e,\quad
       x\mid R_d\text{ for some }t^2\mid d\mid n\}.
$$
Then as $m\to\infty$, without any hypothesis on zeros of L-functions,
$$
 |C(e,e)|\le m^{19/20+o(1)},\qquad
 |C(e,t)|\le m^{9/10+o(1)}\quad(e\ne t).                       \tag{1}
$$
These bounds include even valuations. In particular the **entire** set of
primes through $n$ shared between $R_r R_s$ and
$T=R_{r^2}R_{s^2}R_{r^2s}R_{rs^2}R_n$ has logarithmic weight $o(m)$.

This treats the actual cancellation partners at the square-root cofactor
boundary of [#1007 §7](https://github.com/porarrirr/yamamura-conjecture/blob/2ee3d3cd71fcf8a859dcefb2a858d1a2376d0500/research/strategies/compressed-fourier.md).
In particular $d=rs^2$ is included, with no small-gcd hypothesis on $r-1,s-1$.
The [order obstruction in #1008](https://github.com/porarrirr/yamamura-conjecture/blob/437873cb6897eb0bb2aba4c7174f2929759541a2/research/failures/order-half-boundary.md)
concerns the count on that column alone. Here we also use vanishing
at the prime conductor. The column $R_{rs}$ is outside both sets.

## 2. The lift and the leading digit

Discard $x\mid m$ at cost two. Write $x^a\le n<x^{a+1}$ and
$j=\lfloor n/x^a\rfloor$. Then $1\le j<\min(x,m)$, considering
$x<m$ and $x>m$ separately. Modulo $x$ only denominators divisible by
$x^a$ survive, so $A_n$ reduces to a nonzero scalar times $H_j^{x^a}$.
Monicity of $\Phi_d$ and $x\nmid d$ give a primitive $d$-th root $z$
with $H_j(z)=0$ whenever $x\mid R_d$. Hence
$\mathrm{ord}_d(x)<j$ by removing the zero root.

Put $v=\mathrm{ord}_t(x)$. Except for $O(\sqrt m)$ primes in the
union over $d$, we have
$$
                      x^v=1\pmod{t^2}.                         \tag{2}
$$
Here is a proof of the relative-degree estimate needed for this step,
related to [#1005](https://github.com/porarrirr/yamamura-conjecture/blob/f6d849d4174a4387a59ef4050009e5766f9f0ea1/research/strategies/harmonic-fibre-degree.md).
If (2) fails, the order at $t^2$ is $tv$. The other prime minus
one is not a multiple of $t$ by the size and parity hypotheses. Thus
$g=\mathrm{ord}_{d/t}(x)$ is prime to $t$ and $\mathrm{ord}_d(x)=tg$.
For $y=z^t$ the degree over $\mathbb F_x$ is $g$, and $z$ has degree
$t$ over $\mathbb F_x(y)$. In particular $t<j$.

Grouping the terms of $H_j(z)$ by exponents $i\bmod t$, $1\le i\le t$,
shows that $B_i(y)=0$ with
$B_i(Y)=\sum_{k\ge0,\ i+tk\le j}Y^k/(i+tk)$. Indeed the $z^i$
in this range form a basis. Choose a set $I$ of $h\ge t/2$ indices
having a common row length $l$ (there are at most two lengths). Set
$P(W)=\prod_{i\in I}(W-i)$, $B=\sum_{i\in I} B_i/P'(i)$.
Partial fractions give $B(0)=-1/P(0)\ne0$. For $1\le b<h$ we have
$$
 (Y\partial_Y)^b B_i(y)=
  \sum_{k=0}^{l-1}\frac{(tk)^b-(-i)^b}{t^b(i+tk)}y^k .
$$
The right side is polynomial in $i$ of degree at most $b-1$ after
cancelling the linear factor. The coefficient of degree $h-1$ in
Lagrange interpolation gives $(Y\partial_Y)^b B(y)=0$. Order zero
vanishes too. Since $h<x$ and $y\ne0$, ordinary multiplicity is at
least $h$. The same holds at all $g$ conjugates. Consequently
$hg\le l-1\le j/t$, hence $t^2g\le2j$.
This forces $g\le 2m/t^2<4$ and $x\le 2n/t^2<4m$.
Since $v\mid g$, only a bounded number of residues modulo $t$
are possible. This proves the exception count.

For (2), the $v$ roots modulo $t$ of $Z^v=1$ lift uniquely modulo
$t^2$, since $v\mid t-1$. Thus the primes $x\le m$ in (2) cost
$O(t)$ even without fixing $v$, by using $v=t-1$ in the congruence.
In what follows $x>m$, so $j=\lfloor n/x\rfloor$.

## 3. Counting by height and by residue

Partition $j$ into dyadic intervals $J\le j<2J$. Fix the two orders
$u=\mathrm{ord}_e(x)$ and $v$ above. The number of choices of
$(J,u,v)$ is $m^{o(1)}$ by the divisor bound. Denote the count in a
block by $Z$. Since $x\le n/J$, (2) gives
$$
                   Z\ll v(1+m/J)\ll mv/J.                     \tag{3}
$$
Here and below $r,s\asymp\sqrt m$.

For the harmonic input use the paper bound
[#986 §5](https://github.com/porarrirr/yamamura-conjecture/blob/3a210c7a4fa6ecbfb98984cfcefbfcc0c409aafe/research/strategies/harmonic-orbit-jets.md)
for distinct simultaneous roots of $X^e=1$, $H_j(X)=0$.
It gives
$$
                     u^4\ll e^2J\ll mJ                          \tag{4}
$$
since the primitive root at $e$ has $u$ distinct conjugates.
Section 4 gives a second argument using only the earlier finite
inequality from that paper.

**Same prime.** Suppose $t=e$, so $v=u$. For each digit $j$ use
$D_j=|\mathrm{Res}(\Phi_e,L_j H_j)|$. It is nonzero: reduction
of $L_j H_j$ modulo two is a single monomial, as the highest power
of two through $j$ occurs exactly once as a maximal dyadic divisor.
The cyclotomic constant term is one. Bounding every complex value by
$L_j j$ gives $\log D_j\ll e j\log(2j)$ even with $L_j\le j!$.
Moreover $x^u\mid D_j$: multiplication by $L_j H_j$ on the integral
power basis modulo $\Phi_e$ has determinant of absolute value $D_j$.
Its cokernel modulo $x$ maps onto the degree-$u$ field of the common
root, since $x>j$. Smith normal form gives the divisibility.
Multiplying over $j$ and using distinct primes yields
$$
                         Z\ll m^{1/2+o(1)}J^2/u .               \tag{5}
$$
The finite product comparison is implemented as `height_count`.
Take the seventh power of (3), the third of (5) and substitute (4).
This gives $Z^{10}\le m^{19/2+o(1)}$, proving the first exponent.

**Different primes.** CRT at $e t^2$ bounds the count by
$$
              Z\ll uv(1+\sqrt m/J).
$$
Using $v\le\min(t,2J)$ gives $Z\ll u\sqrt m$.
Combining the fourth power of this estimate with (3) and (4), and
$v\le t$, gives $Z^5\ll m^{9/2}$ as claimed.

The finite statements `same_bound` and `different_bound` use rational
coordinates for the logarithms of $e,J,u,v,Z$ to base $m$ (omit
empty blocks). The linear inequalities extend directly to real
coordinates by the displayed additions, or by rational approximation
with arbitrarily small extra slack. In both cases $\log_m e=1/2+o(1)$.

## 4. Alternative proof via short relations

Here one can bypass the paper step (4) with the finite
`actual_gap` of [#986 §2](https://github.com/porarrirr/yamamura-conjecture/blob/3a210c7a4fa6ecbfb98984cfcefbfcc0c409aafe/research/strategies/harmonic-orbit-jets.md).
The conclusion needed, when $u^3/e^2\to\infty$, is
$$
  1\le b\ll J/u,\qquad 0\le c\ll e/u,\qquad
                 |be-cj|\ll e^2J/u^3=:W.                     \tag{6}
$$
Indeed use $F=u$, $M=\lceil e/u\rceil$, $U=\lceil2J/u\rceil$
there. We have $u<j<2J$, $u<e$, and $896 M^2U\le j$ for large $m$.
When $W=o(e)$, $c=0$ is impossible. For each pair $b,c$ the admissible
digits are in one interval of length $O(1+W/c)$. Thus all corresponding
$x$ lie in one interval of length $O(n(1+W/c)/J^2)$ by the formula
$j=\lfloor n/x\rfloor$. Counting the $v$ residue classes modulo $t^2$
in each interval gives
$$
 Z\ll v\left[\frac{Je}{u^2}(1+m/J^2)+
                       \frac{m e^2}{u^4}\log(2m)\right].       \tag{7}
$$

* If $t=e$ and $u\le m^{7/20}$, use (3) to power $2/3$ and (5)
  to power $1/3$ to get $Z\le m^{5/6+o(1)}u^{1/3}$.
  Otherwise (3) suffices when $J\ge um^{1/20}$. In the remaining
  case $W/e\le e m^{1/20}/u^2=o(1)$ and $u^3/e^2\to\infty$.
  In (7) use $v=u$, $u/2<J<um^{1/20}$ to bound the three
  terms by $O(m^{11/20}+m^{4/5}+m^{19/20}\log(2m))$.
* If $t\ne e$ and $J\ge m^{3/5}$, (3) suffices. For $u\le m^{2/5}$
  use $Z\ll u\sqrt m$ as before. Otherwise $W/e\ll m^{-1/10}$
  and $u^3/e^2\to\infty$. In (7) use $v\ll\sqrt m$, $v<2J$
  for the first and second terms respectively, giving
  $O(m^{4/5}+m^{7/10}+m^{9/10}\log(2m))$.

This argument has no dependence on the sharper uniform orbit
constant or on unproved distribution assumptions for the order classes.

## 5. What a square would still require

Let $P=R_rR_s$ and $M=R_m$, so the entire product is $PMT$.
For a positive integer $A$ put $w(A)=\sum_{v_x(A)\text{ odd}}\log x$
and use a subscript to restrict the primes. All these resultants
are positive by pairing the complex roots and using the nonzero
dyadic reduction. If the discriminant is square, then at every prime
$x\le n$ outside the union $E$ in (1), odd valuation in $P$ forces
odd valuation in $M$. Therefore
$$
 w_{x>n}(P)+
 \sum_{\substack{x\le n\\v_x(P),v_x(M)\text{ odd}}}\log x
 \ \ge\ w(P)-m^{19/20+o(1)}.                                  \tag{8}
$$
This inequality is unconditional under the square assumption.
It is the case $S=\{r,s\}$ of the finite transfer below.
With $S=\{r\}$ or $\{s\}$ the other prime column must also remain in
the complement.

For clarity, here are explicit **additional hypotheses** sufficient to
make (8) nonvacuous. Fix $c>0$. Assume for $i=1,2$ that every positive
nonsquare $a\le\exp(cm)$ has a prime $p$ in
$n/(i+1)<p\le n/i$ with $(a/p)=-1$.
This is a two-band input as in [#980](https://github.com/porarrirr/yamamura-conjecture/pull/980).
For large $m$ it implies $w(P)>cm$. Indeed at such a first-band prime,
$P$ is a nonzero square modulo $p$: the reduction is a scalar times
$X^p$, the degrees are even and the products of roots are one.
At second-band primes the same calculation gives the squareclass
of $((2^r+1)/3)((2^s+1)/3)$ when nonzero, since the nonmonomial
factor is $1+X^p/2$ and taking $p$-th powers permutes the roots.
The two seed factors are $3\bmod4$ and coprime.
In fact a common divisor of $2^r+1,2^s+1$ has $2^2=1$ modulo
that divisor by Bézout on $2r,2s$, and their gcd is three.
Thus the seed product is nonsquare and its logarithm is $O(\sqrt m)$.
The second-band hypothesis excludes square $P$. If its squarefree
part were at most $\exp(cm)$, the first-band hypothesis applied to
that part would contradict the nonzero square reduction.

Hence with this input, either the primes above the degree or the
common odd valuations with $R_m$ through the degree must account for
at least $(c/2-o(1))m$ in (8). The estimates do not rule out either
alternative. The next pointwise problem for [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871)
is to control both, or find a witness at a different conductor.
No residual root is assumed to exist.

## 6. Verification boundary

The Lean file states the finite inequalities in §3 and the transfer
for arbitrary sets of conductors, with the unchanged integer product
of [#539](https://github.com/porarrirr/yamamura-conjecture/pull/539).
`transfer` moves the parity to the complement, `forced_weight`
gives the inequality for any natural weights, and `symmetric` uses a
strict deficit to prove the symmetric group conclusion. For instance
one can use bit lengths as weights. For real logarithms (8) follows by
summing the pointwise implication. The arithmetic and asymptotic
bounds in §§1–5 and the two-band input are outside the Lean verification.

Run with CPython 3.12.16 and python-flint 0.9.0:

```sh
python3 Yamamura/Research/check_prime_square_crossings.py
lake build Yamamura.Research.PrimeSquareCrossings
python3 scripts/verify.py --report .lake/crossing.json
```

The check takes all primes $x\le n$ coprime to $m$ at
$(r,s)=(3,5),(5,7),(7,11),(11,13),(17,23),(31,43)$.
It computes the gcd of $H_j/X$ with $X^n-1$ and subtracts the
proper-divisor root counts. Among 150,878 prime cases there are 12
prime-column and 7 square-containing column contacts, counted by
$(r,s,x,d)$, with no crossing. It checks the actual integer
divisibility in (5) for every prime-column contact. This finite check
neither implies disjointness in general nor tests the two-band input.

## 7. Larger range of prime factors

The gain persists for polynomially unbalanced pairs. This section uses
the uniform paper bound (4) in its original form $u^4\ll e^2J$.

First, for **any odd** $m$ and a prime $e\mid m$ with
$e=m^a$, $a\ge 4/9+\epsilon$, suppose $e\nmid l-1$ for every other
prime $l\mid m$. Then, retaining the same union over all $e^2\mid d\mid n$,
$$
 |C(e,e)|\le m^{o(1)}(m^{(14-9a)/10}+m^{3/4}).                \tag{9}
$$
In particular the condition on the other primes is automatic for
$e>\sqrt m$. To see the lift assertion when $e^2\mid m$, write
$d=e^k d'$ with $k\ge2$ and $e\nmid d'$. Failure of (2) gives order
$u e^{k-1}$ at $e^k$ by the binomial theorem at odd primes,
whereas the order on $d'$ is prime to $e$. Thus the ratio of
orders on $d$ and $d/e$ is still $e$ and §2 applies verbatim.
It gives $g\le2m/e^2$, $x\le2m^2/e^2$, $u\mid g$.
There are $m^{o(1)}$ choices of $u\mid e-1$. Counting the $u$
residues modulo $e$ now costs
$\ll m^{o(1)}(m/e^2)(1+m^2/e^3)$, bounded by the right side of
(9) for $a\ge4/9$. The discarded primes dividing $m$ are also harmless.

In (2), for $x\le m$, fix $u$ and count $O(u(1+m/e^2))$.
For $a\le1/2$ use $u<e$ to get $O(m^{1-a})$, otherwise (4)
with $j<m$ gives $u\ll m^{3/4}$. For $x>m$ we now have
$Z\ll u(1+m^2/(Je^2))$. If the first term dominates apply
$u\ll m^{3/4}$ again. Otherwise take the seventh power of the
second term and multiply by the third power of
$Z\le m^{o(1)}eJ^2/u$ from §3. Using $u^4\ll e^2 J$ gives
$Z^{10}\le m^{o(1)} m^{14}/e^9$.

Next take $m=rs$ with $m^{4/9+\epsilon}\le r<s$, $r\nmid s-1$,
without the upper bound $s<2r$. For $e\ne t$, $e=m^a$,
$t=m^{1-a}$, we have
$$
 |C(e,t)|\le m^{\max(7a+1,5-a)/5+o(1)}.                       \tag{10}
$$
The discarded lifts cost at most $m^{7/9+o(1)}$ by the argument
just given at $t$. The primes in (2) through $m$ cost
$O(t+m/t)$. Above $m$, the first term $v$ of the projection is
also harmless, leaving $Z\ll e^2v/J$. The full CRT count is
$Z\ll uv(1+e/J)\ll u(t+e)$ by $v<2J$. Thus
$$
                  Z^5\ll e^4 t(t+e)^4,
$$
which gives (10). Both exponents in (10) are strictly below one
for $4/9\le a\le5/9$. The strict margin at $4/9$ in (9) comes
from $\epsilon$. Consequently the $o(m)$ deletion and §5 apply
throughout this larger range, with the error $m^{19/20+o(1)}$ in
(8) replaced by $m^{1-\delta+o(1)}$ for
$\delta=\min(9\epsilon/10,1/45)$. Indeed the smaller prime still
grows as a power of $m$, so $\log(((2^r+1)/3)((2^s+1)/3))=o(m)$.
