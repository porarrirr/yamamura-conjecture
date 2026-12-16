# A power lower bound for discriminant rank in short root progressions

Paper proof candidate for [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871)
and #1, node `short-window-binary-rank`. The period argument and a weighted finite test at a prescribed root
are checked in Lean. The analytic prime selection, rectangular sign
argument and rank consequence are on paper.

## 1. Statement

Fix $0<\epsilon\le1$ and put $H=\lfloor(\log X)^\epsilon\rfloor$.
There is $c=c(\epsilon)>0$ such that, for all sufficiently large $X$,
every progression
$$
 m_j=m_0+2aj\in[X,1.01X]\qquad(0\le j<H)
$$
with $m_0$ odd and $a>0$ divisible by at most $H^c$ distinct primes
satisfies
$$
 \dim_{\mathbb F_2}\left\langle
   [\operatorname{disc}(F_{m_j^2})]:0\le j<H
 \right\rangle \ \ge\ H^{1/3+c}.                         \tag{1}
$$
Brackets denote rational squareclasses. Thus at least this many
independent classes can be selected. By the checked
[odd-square equivalence](../../Yamamura/Research/OddSquareReduction.lean)
each selected degree has symmetric Galois group.
We can restrict to composite roots by taking progressions of odd
multiples of a fixed odd prime. A progression of consecutive odd
roots also has a subprogression of such multiples of 3 of length
$\asymp H$, and the proof below is unchanged for $H\asymp(\log X)^\epsilon$
with fixed comparison constants (decrease $c$ if necessary).

The starting point is [#829, Sections 3–4](https://github.com/porarrirr/yamamura-conjecture/blob/83f23073a0a779e4005d24ae62540c429ff21cf0/research/strategies/sublog-root-windows.md).
Its multiplicity estimate gave a logarithmic rank lower bound. The
new steps are a fixed power gap above the square root in the orders,
a nonzero mixed difference involving **all** factors of each period,
and extension of a binary relation using the sum of the periods.
Overlapping periods are permitted. [#934](https://github.com/porarrirr/yamamura-conjecture/pull/934)
instead uses actual odd valuations in windows starting at the
square-root scale of $X$. Here the rows use unit signs only.
Nothing guarantees a witness for the initial root or for prime
roots in a short progression.

## 2. Common primes with rough squarefree orders

Write $P=H^\lambda$ where $0.6<\lambda<2/3$ will be chosen below,
$L=\log P$, $K=\log(X^2/(5/2))$. There exist $\theta,\delta>0$
depending only on $\epsilon$, uniform in this range of $\lambda$,
such that $\gg_\epsilon P/L^3$ primes $p\in(P,2P]$ satisfy
$$
 p\equiv7\bmod8,\quad 2p^e<m^2<3p^e\quad(X\le m\le1.01X)
 \text{ for a common }e=e(p),\qquad
 d=\operatorname{ord}_p(2)>P^{1/2+\delta},
$$
with $(p-1)/2$ squarefree and all its prime factors $>P^\theta$.
In contrast with #829, $2$ is a square and $-1$ is a nonsquare.
Thus $d$ is odd, and $1+2^t$ **never vanishes** modulo $p$.

Here are details of the distribution input and parameter change.
Periodize $\psi(uL)$ to form $w(u)$, with $0\le\psi\le1$ smooth,
nonzero and supported on $(-1/100,1/100)$. Take $W(y)=w(K/\log y)$,
$\beta=\int_0^1 w\asymp1/L$. At a point of positive weight,
$|K-e\log y|<0.02$, sufficient for the whole root interval.
On $(P,2P]$, for some $\nu>0$ depending only on $\epsilon$,
$$
 \sum_{y\equiv b\bmod t}W(y)=\beta P/t+O(P^{1-\nu}/t)
 \quad(t\le P^{4/5}),                                    \tag{2}
$$
$$
 \sum_{t\le P^\nu}\max_{(b,t)=1}
 \left|\sum_{p\equiv b\bmod t}W(p)\log p-\beta P/\varphi(t)\right|
 \ll_{A,\epsilon} P/L^A                                  \tag{3}
$$
for each fixed $A$, with integers in (2) and primes in (3).

To justify the use of #829 at this scale, the Fourier coefficients
of $w$ have bounded absolute sum and tail $O(P^{-4})$ beyond $P$.
For $1\le |h|\le P$ write $T=|h|K/L^2$. Now
$P^{1.4}\le T\le P^{2/\epsilon+2}$ for large $P$.
The $k$-th derivative of $hK/\log y$ is
$(-1)^k h K y^{-k}Q_k(\log y)$ where
$Q_1(v)=v^{-2}$, $Q_{k+1}=kQ_k-Q_k'$.
Thus $Q_k(v)\asymp v^{-2}$ and $-Q_k'(v)\asymp v^{-3}$.
Use the derivative test: on an interval of length $O(N)$,
$|g^{(k)}|\asymp U/N^k$ and $N^\xi\le U\le N^{k-\xi}$
give a power saving for the exponential sum for fixed $k\ge2$ and
$0<\xi<1/2$. This follows from the second derivative estimate and
van der Corput differencing, as in #829. In detail for $U=N^u$
use shifts to $N^{\max(1-u/2,\xi/4)}$, discarding the first
$N^{-\xi/8}$ fraction. By the mean value theorem the next parameter
is comparable to $U$ times the shift divided by $N$, between
$N^{\xi/4}$ and $N^{k-1-\xi/4}$ up to constants. The starting
estimate is [Graham–Kolesnik, Theorem 2.2](https://assets.cambridge.org/97805213/39278/excerpt/9780521339278_excerpt.pdf).

For (2) substitute $y=b+tj$, $N=P/t\ge P^{1/5}$, $U=T$.
For (3) the zero mode follows by
[Bombieri–Vinogradov](https://kskedlaya.org/ant/chap-bombieri.html)
and removal of prime powers. For a nonzero mode include any linear
phase $\alpha y$ and write, with the cutoff $P^{1/8}$,
$$
 \Lambda=\mu_{\le}*\log+\Lambda_{\le}
  -\mu_{\le}*1*\Lambda_{\le}+\mu_{>}*(1*\Lambda_{>}).
$$
The short term vanishes. For the two terms with a short variable
$\le P^{1/4}$ apply the derivative test to the other variable and
partial summation for log weights. On a dyadic block of the last
term let $ml\in(P,2P]$, $m\asymp M$, $l\asymp J$, $M\ge J\gg P^{1/8}$.
Apply Cauchy–Schwarz in $m$ then expand. The diagonal costs
$O(L^4 M^2J)$ in the squared bound. Off the diagonal the derivative
parameter in $m$ is comparable to
$T|l-l'|/(J L)$ by the estimate on $Q_k'$, hence at least $P^{0.8}$
for large $P$. This is the important lower bound after changing the
scale. Since $M\gg P^{1/2}$, taking $k>10(2/\epsilon+3)$ suffices in
all the tests. The remaining squared bound is
$O(L^4 M^{2-\sigma}J^2)$ with $\sigma>0$. The linear phase does not
affect these derivatives. Summing blocks and expressing congruences
as averages of additive characters gives (3) on shrinking $\nu$.

Sieve the primes in (3) in class 7 modulo 8 by removing
$p\equiv1\bmod\ell$ for odd primes $\ell\le z=P^\theta$.
The remaining total $W(p)$ is $\gg\beta P/(\theta L^2)$ for small
fixed $\theta$. This uses the dimension-one lower sieve with local
densities $1/(\ell-1)$ and level $z^{C_0}$ with $C_0$ a sufficiently
large fixed constant, $C_0\theta<\nu/4$. We recall the elementary
version used here and for the two upper bounds below. Group the primes
into $(z^{2^{-i-1}},z^{2^{-i}}]$, upper and lower truncate inclusion-
exclusion in group $i$ at $2(i+B)$ and $2(i+B)-1$. Denote the
bounds by $U_i,L_i$. The product of indicators is between
$\prod U_i-\sum_i(U_i-L_i)\prod_{j\ne i}U_j$ and $\prod U_i$.
For local probabilities $1/(\ell-1),1/\ell$ or $2/\ell$ at odd
primes, the group products are bounded below absolutely by Mertens
and the difference in the independent model is at most
$M^{2(i+B)}/(2(i+B))!$ for absolute $M$. Fix $B$ to make the sum
of relative errors below $1/4$. Expansion needs only
$C_0=\sum_i 2(i+B)2^{-i}$ and costs $O(1+\log\log P)$ times the
sum of the absolute remainders. The main products for one and two
classes have sizes $\asymp1/\log z$ and $\asymp1/(\log z)^2$.

Discard $p$ with $(p-1)/2$ not squarefree at cost $O(P^{1-\theta})$
by summing over squares above $z^2$. Primes with
$d\le P^{1/2-\delta}$ cost $O(P^{1-2\delta})$ by bounding the log
of the product of $2^j-1$ up to this threshold. To treat
$P^{1/2-\delta}<d\le P^{1/2+\delta}$, use that all such $d$ are
rough. The sum of $1/d$ over rough integers in this range is
$\ll\delta/\theta$ for large $P$: on each of $O(1+\delta L)$
dyadic intervals of length $D$ the one-class upper sieve gives
$O(D/(\theta L))$, with remainder $O(1)$ per modulus.

For fixed such $d$, write $p=du+1$. Sieve integers $u$ with weight
$W(du+1)$, excluding the two classes $\ell\mid u(du+1)$ for each
odd $\ell\le z$. They are distinct because $d$ is rough.
By (2) at $dt\le P^{4/5}$ the main parameter is $\beta P/d$
and the remainder at $t$ is $O(2^{\omega(t)}P^{1-\nu}/(dt))$.
The total remainder is negligible by $C_0\theta<\nu/4$.
This gives $\ll\beta P/(d\theta^2 L^2)$, so the relative cost
of the whole transition range is $O(\delta/\theta^2)$.
Fix $0<\delta<1/20$ sufficiently small after $\theta$. As $W\le1$,
the claimed prime supply follows.

## 3. Every large order has a mixed binary difference

For one selected $p$ let $G=\mathbb Z/d=\prod_{q\mid d}\mathbb F_q$
by CRT, with $k=\omega(d)\le1/\theta+1$ factors. Define
$$
 f(t)=\left(\frac{3(1+2^t)}p\right),\qquad
 g(j)=f((m_0+2aj)^2).
$$
Suppose $\gcd(a,d)=1$. We show that one can select **two** values of
$j$ in each coordinate so that the product of $g$ at the $2^k$
corners equals $-1$.

For independent uniform pairs $(t_i,t_i')$ in each coordinate let
$Q(f)$ be the expectation of the product of $f$ at all corners.
The increments $t_i'-t_i$ are independent of the base point and the
chance of any zero increment is at most $kP^{-\theta}$. Otherwise
all $2^k$ offsets in $G$ are distinct. Conditional on these increments,
$2^t$ is uniform on a subgroup of order $d$. Pull it back through
$y^{(p-1)/d}$ on $\mathbb F_p^\times$. The binomials with these
offsets have disjoint simple roots, so the
[Weil character bound](https://people.cs.uchicago.edu/~laci/reu02/paley.pdf)
yields
$$
 0\le Q(f)\ll kP^{-\theta}+2^k\sqrt p/d=o_\epsilon(1).
$$
Nonnegativity also follows by averaging in the last pair first.

If every such product for $g$ were positive, the same would hold for
$f$ restricted to the Cartesian product $E$ of the quadratic residues
including zero: the affine map is onto in each coordinate, so any pair
of squares can be lifted separately. When $k=1$ this forces constancy
on $E$, which by itself need not contradict the mean bound.
Here we separate the prime-order case. For prime $d$ put
$B(t)=R^{-1}\sum_{i=1}^R f(i^2t)$, $R=\lfloor L^2\rfloor$.
Its mean on $E$ equals that of $f$. In the full second moment,
each off-diagonal term is $O(R^2\sqrt p/d)$ by pulling back the
two binomials, of distinct degrees $i^2(p-1)/d$ and $j^2(p-1)/d$.
Both are separable for large $P$ and the larger has an unmatched
simple root. Thus $\mathbb E_G B^2\ll1/R+R^2\sqrt p/d=o(1)$.
Cauchy–Schwarz and $|E|\ge d/2$ rule out constancy.

For $k\ge2$, fix one reference point in $E$. Taking the rectangle
between it and each variable $t\in E$ expresses $f(t)$ as the product
of the other $2^k-1$ corner functions, each missing at least one
coordinate. Group them by one missing coordinate and extend by zero
outside their projected domains. Absorb each single-coordinate
indicator of $E$ into a function missing a **different** coordinate.
Thus there are functions $|u_i(t_{\ne i})|\le1$ such that
$$
 2^{-k}\le |E|/d =
 \mathbb E_{t\in G}f(t)\prod_i u_i(t_{\ne i})\le Q(f)^{1/2^k}.
$$
The last inequality follows by applying Cauchy–Schwarz successively
to the average over all coordinates other than $i$, each time dropping
the factor missing $i$ and introducing an independent copy of coordinate
$i$. At each step all copies of the next factor to be dropped are
independent of its omitted coordinate and their product is bounded by 1. This contradicts the estimate above, uniformly
because $k$ is bounded. The required negative rectangle follows.

## 4. Independence in the original short progression

Remove primes with $(a,d)>1$. Each prime factor of $a$ costs
$O(P^{1-\theta})$ choices by divisibility of $p-1$, so the loss is
negligible if $c<\lambda\theta/2$. A fixed $d$ can occur at most
$2P/d\ll P^{1/2-\delta}$ times. We have
$\gg P^{1/2+\delta}/L^3$ distinct orders. Take
$\lambda=1/(3/2+\delta/2)$, which lies in the range used above.
Since $H=P^{3/2+\delta/2}$ and $d\le P$, we may retain
$\lfloor P^{1/2+\delta/2}\rfloor$ distinct orders with
$\sum d\le H$. This number exceeds $H^{1/3+c}$ for sufficiently
small fixed positive $c$.

Encode each $g(j)$ as a bit, 1 for a negative sign. A nonempty sum
of rows cannot vanish for all $j$. Choose an order $d$ maximal for
divisibility among its rows. Lift the negative rectangle of Section 3
to the lcm of their periods, setting unmentioned coordinates to zero.
All periods are squarefree. Each other row misses at least one of the
varying coordinates, so contributes zero to the binary sum over this
rectangle. The selected row contributes one.

A relation on the first $\sum d$ indices would extend to all
nonnegative indices. Take the difference at the shift of one period.
This removes its row and leaves a relation of length at least the sum
of the remaining periods. Induction forces the difference to vanish
everywhere, and the original sum is periodic and zero throughout its
first period. [PeriodRank.propagate and no_relation](../../Yamamura/Research/PeriodRank.lean)
prove these two finite steps for given witnesses. The periodic
extension concerns the sign formula only. We need it to equal a
discriminant character only in the original progression.

For $n=m^2$ odd and $2p^e<n<3p^e$, the cleared polynomial reduces to
a nonzero scalar times $(Z(Z+2))^{p^e}$. Its resultant against
$1+\cdots+Z^{n-1}$ therefore has the character of $3(1+2^n)$,
by the [second-band formula](../../Yamamura/Research/SecondBandCoefficients.lean).
This is always a unit here. The [actual discriminant](../../Yamamura/Research/TruncatedLogConductorProduct.lean)
differs by a rational square. The unit characters on these integer
representatives annihilate every rational square relation, even when
$p\mid m$. The binary row rank thus bounds the discriminant rank from
below and proves (1).

## 5. Finite check

Run `python3 Yamamura/Research/check_period_rank.py` (Python 3.12.16,
standard library) and `lake build Yamamura.Research.PeriodRank`.
For $m_0=319\cdot 2^{100000}+1$, $a=1$ and $H=69320$ the whole
progression lies strictly in the third dyadic quarter. The check
takes the first prime for each distinct squarefree order $d>\sqrt p$
among primes $7\bmod8$ below 45,000 in a common second band.
All 39 such orders give an odd rectangle. Taking the shortest
periods until the next would exceed the window leaves 25 with sum
66,171. Their lcm has 60 digits. The script verifies each lifted
rectangle against every period not divisible by its own, then directly
row reduces the sign matrix. The rank is 25 with pivots at indices
0 through 24. Thus even the first 25 discriminants here are independent.
This is an integer calculation for this progression. It supplies no
uniform cutoff and each of the first 25 roots already has a local detector.

The open step for #871 is to force nontriviality of the class at a
specified surviving root, including one omitted by every independent
subfamily. The rank estimate alone cannot do so.

## 6. A test at a prescribed root

The weighted prime selection in Section 2 also has a pointwise
consequence. It allows prime roots, either choice of square root
independently at each auxiliary prime, and missing prime factors.
In contrast, [#823](https://github.com/porarrirr/yamamura-conjecture/blob/1444e8f7a1f334f9621c7492cf23af0e4f2b997e/research/strategies/smooth-odd-witness-every-scale.md)
imposed divisibility of the root by an entire odd lcm to obtain
many actual odd valuations. The present conclusion uses unit signs.

Take $P=(\log X)^{1/3}$ and $L=\log P$. There are constants
$0<\theta<1/10$ and $\kappa>0$ such that for any fixed $A>0$,
all sufficiently large $X$ and **each** odd $m\in[X,1.01X]$, put
$$
 E_t(m)=\sum_{\substack{P^\theta<q\le P^{1-\theta}\\
                 q\ {\rm prime},\ q\nmid m^2-t}}\frac1q .
$$
If for even one integer $4\le t\le A\log L$ we have
$E_t(m)<\kappa$, then $\gg P/L^3$ primes $p\in(P,2P]$ detect
**that same root**. In particular the Galois group is symmetric.
This allows $t=a^2$ for any fixed $a\ge2$, without fixing a common
sign of $m$ modulo the primes dividing $m^2-a^2$. A residual root
must obey $E_t(m)\ge\kappa$ for every indicated $t$.

### Proof

Use (2) and (3) of Section 2. For this $P$ the Fourier parameter
starts at $K/L^2\asymp P^3/L^2$, within the proved range
(equivalently take $\epsilon=8/15,\lambda=5/8$ up to rounding).
We will also use (2) up to modulus $P^{1-\theta/2}$ with a
possibly smaller saving $\nu_\theta>0$. This follows from exactly
the same substitution since $P/t_{\rm mod}\ge P^{\theta/2}$:
take the derivative order large enough in terms of $\theta$.
This extension is only used for upper bounds **after** fixing $\theta$.

Write $D$ for the positive squarefree part of $3(1+2^t)$.
Then $D\equiv3\bmod8$ and $D\le 6L^{A\log 2}$. We have $D\ne3$
since $(y-1)(y+1)=2^t$ in positive integers would require the
two even powers of two to be 2 and 4. Thus $D$ has a prime
factor $\ell\ge5$. Require
$$
 p\equiv7\bmod8,\quad p\not\equiv 0,1\bmod q\ (q\mid D,\ q\ {\rm prime}),
 \qquad (D/p)=-1.
$$
At least one third of the classes satisfying the first two
requirements satisfy the third: by quadratic reciprocity, after the
other residues are fixed either sign at $\ell$ has at least
$(\ell-3)/2$ choices among $\ell-2$.

As in Section 2 sieve $(p-1)/2$ free of all prime factors up to
$z=P^\theta$. The first two restrictions modulo $D$ already
incorporate the sieve at its prime factors. The proportion of
reduced classes retained there before the sign restriction is
$\prod_{q\mid D}(1-1/(q-1))$, with $q$ prime. This restores
exactly the omitted local factors in the remaining sieve.
Use (3) at moduli $8Dv$, $v\le z^{C_0}$ coprime to $2D$.
The number of residue classes to sum is at most $D$, a fixed
power of $L$ absorbed by (3). With $\theta$ sufficiently small,
the total $W$ weight is at least $c_0\beta P/(\theta L^2)$,
$c_0>0$ absolute. Discard nonsquarefree $(p-1)/2$ as before.

If $(p-1)/2$ has a prime factor $>P^{1-\theta}$ then
$(p-1)/2$ is itself prime by roughness and $(p-1)/2<P$.
These $p=2v+1$ with $v$ prime cost $O(\beta P/L^2)$ by the
two-class upper sieve on $v(2v+1)$ with weight $W(2v+1)$.
Here use (2) at moduli twice the sieve moduli and a sufficiently
small **fixed** power of $P$ as sieve cutoff, independent of
$\theta$. Choose $\theta$ small enough that at least half the
lower bound remains.

For each missing $q$ in $E_t(m)$ count the remaining primes
with $q\mid(p-1)/2$. Write $p=2qv+1$ and sieve $v(2qv+1)$ up to
$P^\xi$ at odd primes with
$0<\xi<\theta/(4C_0)$. The two forbidden classes are distinct
because $q>P^\theta$. With sieve modulus $w\le P^{C_0\xi}$,
(2) applies to classes modulo $2qw\le P^{1-\theta/2}$.
Its error is
$O_\theta(2^{\omega(w)}P^{1-\nu_\theta}/(qw))$.
Summing with the sieve coefficients gives
$\ll_\theta\beta P/(qL^2)$ including the main term. The total lost
weight is thus $\ll_\theta E_t(m)\beta P/L^2$. Choose $\kappa$
sufficiently small and fixed. Since $W\le1$, at least
$\gg P/L^3$ primes remain. For each, $(p-1)/2$ is squarefree and
divides $m^2-t$. As 2 is a square modulo $p$,
$$
 \left(\frac{3(1+2^{m^2})}{p}\right)
 =\left(\frac{3(1+2^t)}p\right)=-1 .
$$
This gives the assertion directly. The excluded seed $t=1$ would
give the constant square 9 and cannot give this proof.

### Finite sufficient condition

[PeriodRank.prescribed](../../Yamamura/Research/PrescribedPeriod.lean)
proves the following statement in Lean (graph node
`prescribed-period`). Assume $m$ odd, $t\le m^2$. Take any finite
set of second-band primes $p\ge5$ for $m^2$ with negative seed
symbol at $t$. For each take a squarefree period $d_p$ with
$2^{d_p}=1\bmod p$, supported on a finite set $Q$ of primes.
Give the tests arbitrary nonnegative weights $w_p$ and take costs
$b_q\ge\sum_{p:q\mid d_p}w_p$. If
$$
 \sum_{q\in Q,\ q\nmid m^2-t}b_q<\sum_p w_p,
$$
some $p$ detects $m$. The theorem gives nonsquareness and the
symmetric Galois group for every degree $(mp^j)^2$, $j\ge0$, at
that selected $p$. In the paper argument take $d_p=(p-1)/2$,
$w_p=W(p)$ and $b_q=C_\theta\beta P/(qL^2)$ with a sufficiently
large constant. The asymptotic construction of these data is
`prescribed-period-sieve` and remains a paper argument.
Run `lake build Yamamura.Research.PrescribedPeriod`.

### Prime roots and a mixed-sign check

The condition is nonvacuous even for prime roots in every large
interval as above. For example take $t=4$ and let $M$ be the product
of the primes in the sum, *before* testing divisibility. Then
$\log M=O(P)=o(\sqrt{\log X})$. Omit, if necessary, a single
prime from $M$ so that the exceptional primitive conductor in
[Landau–Page, as used by Maynard, p. 11](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/B49458BB98CB2D9C93ACF3BB09B4B08D/S0010437X16007296a.pdf)
does not divide the remaining modulus. This costs at most
$P^{-\theta}$ in $E_4$. Prescribe either $2$ or $-2$ separately
at every remaining prime. The prime number theorem in progressions
gives $X^{1-o(1)}$ prime roots for **each** prescription. Indeed
use a fixed nonnegative smooth weight supported in $(1,1.01)$
and the [smoothed progression formula (11.7)](https://www.homepages.ucl.ac.uk/~ucahpet/IANTnotes2018.pdf).
After the omission any exceptional terms have zeros at most
$1-c/\sqrt{\log X}$, so even multiplying their individual
contributions by $M$ gives a negligible relative error. The absolute
error $O(X\exp(-c'\sqrt{\log X}))$ and prime powers are negligible
as well. Odd multiples of 3 satisfying the prescription also exist
by CRT. Taking $X=\sqrt{(8/5)2^j}$ places the entire interval in
the strict third quarter.

For a finite check run `python3 Yamamura/Research/check_period_rank.py`.
Take the least $m\ge319\cdot2^{100000}$ congruent to 3 modulo 6 and
alternating $-2,2$ over the 50 primes from 11 through 251. Among
$p\equiv7\bmod8$ below 45,000 satisfying the second band, requiring
$(51/p)=-1$ and $(p-1)/2$ squarefree supported on these 50 primes
leaves exactly $1559,7487,11447$. For $1559$ the factors of 779
are 19 and 41, and $m$ has residues $2,-2$ respectively. The script
checks the actual negative signs and strict dyadic condition. It
does not use an asymptotic cutoff.

Now change just the residue modulo 197 to zero and take the least
root above the same lower endpoint. All three primes are still in
the common band. With unit weights the costs $b_q=197/q$ dominate
the incidences at every one of the 50 primes, and the single missing
factor 197 costs 1 out of 3. The actual signs are $-1,+1,-1$ in
the displayed order. The script checks this loss with rational
arithmetic.

The general pointwise problem remains for roots whose differences
$m^2-t$ miss too many of the indicated primes for every usable $t$.
No passage from the window rank to detection of such a root has
been established.
