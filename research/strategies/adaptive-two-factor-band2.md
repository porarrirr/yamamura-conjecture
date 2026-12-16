# A subpower exceptional set for the second band

Paper candidate for #870 and #871, graph item `adaptive-band2-sieve`.
The [checked local implication](../../Yamamura/Research/OddSquareCriterion.lean)
is `OddSquare.Detects.nonsquare`, including the case where the test prime
divides the root. The [residual definition](../../Yamamura/Research/OddSquareReduction.lean)
requires the absence of *all* such tests.

The [dense graph supplement](dense-two-factor-band2.md) improves the
fourth power below to a square and treats arbitrary rational discriminant
squareclasses. A [recovery algorithm](adaptive-band2-recovery.md) lists
the exceptions to the finite test, which include every residual root.

## Claim and scope

Use the splitting input (K) below. Put $P=(\log T)^{200}$ and $L=\log P$.
Among odd $m\in[T,21T/20]$, at most

$$
\exp\!\big(O((\log\log T)^4)\big)
$$

have fewer than $\lfloor\sqrt P\rfloor$ distinct primes
$p\in[P,2P]$ satisfying

$$
2p^e\le m^2 < 3p^e\quad\text{for some integer }e\ge1,
\qquad \left(\frac{3(2^{m^2}+1)}p\right)=-1.
$$

Summing over geometric intervals, this bounds the number of residual
roots up to $X$ by $\exp(O((\log\log X)^4))=X^{o(1)}$, prime and
composite combined. By the checked odd-square reduction the same upper
bound applies to the number of odd square degrees $m^2\le X$, $m\ge3$,
failing the symmetric group conclusion. The count does not decide
whether **any** residual root exists. The first remaining pointwise
obligation is to exclude a square discriminant at each prescribed survivor.

The [#228 archive](https://github.com/porarrirr/yamamura-conjecture/tree/ad37f3f48c86dad476a7ef81445db3202d481f1c)
and [#457 paper](https://github.com/porarrirr/yamamura-conjecture/blob/fdd34cceacd5acc6507eae033867a321a58a8812/research/strategies/polylog-band2-window-sieve.md)
use a single large prime in the order and obtain a square-root exponent
up to subpower losses, with no Kummer input. #457 reaches shorter windows.
Here the gain comes from keeping **two varying parts** of the order.
For each large prime, the set of possible exponent residues can be cut
repeatedly. When those cuts stop, orthogonality forces a small set of
residues on the other part. No independence between different prime
fields is used.

## 1. Analytic input

Write $\ell$ for a prime in $[P^{0.020},P^{0.021}]$. Use the following
bound, uniform in $\ell$,

$$
\#\{P<p\le2P:\ p\text{ prime},\ \ell\mid p-1,\
2^{(p-1)/\ell}=1\bmod p\}
\ll \frac{P}{\ell(\ell-1)L}+P^{31/32}. \tag{K}
$$

This is an **external** input. Here is its deduction if one uses
[Cureton–Thorner, Theorem 1.1](https://hexagonmath.org/2610.00200v2)
for the fields $E=\mathbb Q(\zeta_\ell,2^{1/\ell})$.
The [external Lean project](https://github.com/AxiomMath/DedekindZetaZeroFree)
is not linked to this repository. Dirichlet GRH by itself is not the
input being invoked.

The displayed congruences are precisely complete splitting away from
$2\ell$. The cyclotomic extension is unramified at 2, so Eisenstein
over a prime above 2 gives $d=[E:\mathbb Q]=\ell(\ell-1)$.
The tower formula with the polynomial discriminant of $X^\ell-2$
gives $\log |D_E|\ll d\log(2\ell)$. For fixed smooth $f\ge0$ supported
in $(1/2,3)$ and at least 1 on $[1,2]$, the smoothed prime-ideal sum
with von Mangoldt weights and test $f(N\mathfrak a/P)$ is

$$
\ll_f P+P^{31/32}(\log|D_E|+d).
$$

Indeed use the smoothed explicit formula, shift the Mellin line to
$-1/2$, and bound the zero sum by the rapid decay of the Mellin
transform and the unit-height zero count
$O(\log|D_E|+d\log(2+|t|))$. The trivial contribution at 0 is $O_f(d)$
and the line integral is $O_f(P^{-1/2}(\log|D_E|+d))$ by the functional
equation. See [Primitive roots for every admissible integer base, §9](https://github.com/openai/math/blob/main/preprints/Primitive-roots-for-every-admissible-integer-base-October-4-2026/primitive-roots-all-integer-bases.pdf)
for the smoothed argument. We use the $31/32$ input above and the explicit
$\log(2\ell)/L=O(1)$ here. The smaller range in that paper's Proposition
2.2 alone does not cover the primes needed here. Each completely split
prime contributes at least $dL$, giving (K).

## 2. A dense family of two-part orders

Let $A=\log(T^2/2)$. Use all integers $e$ with
$5P/4\le\exp(A/e)\le7P/4$ and the intervals

$$
I_e=\left(\exp((A-\log(5/4))/e),\exp(A/e)\right].
$$

They lie in $[P,2P]$ for large $T$. Their primes serve **every**
$m\in[T,21T/20]$, since $3p^e>6T^2/5$ and $(21/20)^2<6/5$.
The number of intervals is $\asymp A/L^2$, and each has length
$\asymp PL/A\asymp P^{0.995} L$. They are disjoint since
$A>(e+1)\log(5/4)$. Their total length $W$ is $\asymp P/L$.
The union is important for retaining enough graph edges.

We use [Perelli–Pintz–Salerno, Theorem on pp. 529–530](https://www.numdam.org/article/ASNSP_1984_4_11_4_529_0.pdf)
with $x=2P$, $\theta=0.99$ and level exponent $0.48<\theta-1/2$.
In the maximal short-interval Chebyshev estimate, partition each
$I_e$ into pieces of length at most $x^{0.99}$ including its remainder.
There are $O(W/x^{0.99})$ pieces in all. The errors for their union
summed over moduli $q\le P^{0.46}$ are $O_D(W/L^D)$ for every fixed
$D>0$. In passing to prime log weights, even the bound
$O(P^{0.46+1/2}L^2)$ for all prime-power errors suffices.

Mark a prime $P^{0.020}< r\le P^{0.021}$ dividing $p-1$.
Set $C_P=\sum_r 1/\varphi(r)\asymp1$ by Mertens.
The number of marked pairs $(p,r)$ for primes in the union is
$(1+o(1))C_P W/L$ by the preceding estimate, as $\log p=L+O(1)$.
Their total $\log(p-1)$ weight is $(1+o(1))C_P W$.

We claim $\gg W/L$ pairs have a prime $s>P^{0.54}$ dividing $p-1$.
Factor $\log(p-1)$ as the sum of $\log u$ over prime powers $u^j\mid p-1$.
Normalize contributions by $C_P W$.

* Discard repeated marked factors at a cost $o(1)$. Each $p$ has
  boundedly many markings and at most $\sum_{v>P^{0.020}} 2P/v^2$
  integers $p-1\le2P$ are divisible by such a square. The marked
  factors themselves use at most $0.021+o(1)$.
* For $u\ne r$, $u^j\le P^{0.437}$ apply the short-interval estimate
  with modulus $ru^j\le P^{0.458}$. Each modulus has at most two
  representations. By $\sum_{u^j\le z}\log u/\varphi(u^j)=\log z+O(1)$
  the contribution is at most $0.437+o(1)$.
* Larger powers with $j\ge2$ are negligible by summing $2P/u^j$
  over $u^j>P^{0.437}$, splitting at $u=P^{0.437/2}$.
  The sum is $O(P^{1-0.437/2})$ before logarithmic weights.
* For $P^{0.437}<u\le P^{0.54}$ apply
  [Montgomery–Vaughan, Theorem 2](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)
  on each interval to $p\equiv1\bmod ru$. Its denominator contains
  $\log(|I_e|/(ru))\ge (0.974-\log u/L-o(1))L$.
  Prime partial summation gives a normalized bound
  $2\int_{0.437}^{0.54}(0.974-v)^{-1}\,dv+o(1)$.

The total is at most
$0.458+2\log(0.537/0.434)+o(1)<0.90$ for large $P$.
The remaining log mass proves the claim. The prime $s$ is unique and
simple. If $s$ does not divide $\operatorname{ord}_p(2)$ then $p$
divides $\prod_{1\le j\le 2P^{0.46}}(2^j-1)$, costing $O(P^{0.92})$
primes. Summing (K) over $r$ costs
$O(P^{1-0.020}/L+P^{31/32+0.021})=o(P/L^2)$ more primes.

Thus $\gg P/L^2$ pairs remain, with $p-1=hrs$, both selected primes
simple and dividing $\operatorname{ord}_p(2)$. Bin $r,s$ in dyadic
intervals with left endpoints $R,S$. There are $O(L^2)$ bins.
In one bin $\gg P/L^4$ pairs remain and $h\le2P/(RS)$.
Fixing one $h$ gives a bipartite graph from row primes $r$ to
column primes $s$ with edge count

$$
E\gg RS/L^4.
$$

An edge determines $p=hrs+1$. The same $p$ on two edges would give
the same $s$ by uniqueness, then the same $r$ since $h$ is fixed.
There are $O(R/L)$ rows and $O(S/L)$ columns by the prime number theorem.

## 3. Row correlations on a single edge

Freeze $m\bmod h$, at a cost of at most $2P$ classes. For each edge
use CRT idempotents $e_h,e_r,e_s$ for $h,r,s$ modulo $p-1$.
Set $a=2^{e_h m^2}$, $b=2^{e_r}$ and $g=2^{e_s}$ in $\mathbb F_p^*$.
The orders of $b,g$ are $r,s$. With $x=m^2\bmod r$ and $y=m^2\bmod s$,
the sign of interest is

$$
f_x(y)=\chi_p\big(3(1+ab^x g^y)\big).
$$

Crucially, the sieve stores possible **exponents** $y$ in the whole
$\mathbb Z/s$, and converts to root residues only at the end.
For $x\ne x'$ the two coefficients $ab^x,ab^{x'}$ differ. Therefore

$$
\left|\sum_{y\bmod s} f_x(y)f_{x'}(y)\right|\le 3\sqrt p.
$$

Indeed replace $g^y$ by $z^d$ for $d=(p-1)/s$, sum over $z\ne0$
and divide by $d$. The product of the two binomials is squarefree
of degree $2d$, since $p\nmid d$ and the root sets are disjoint.
[Weil's quadratic character bound](https://people.cs.uchicago.edu/~laci/reu02/paley.pdf#page=3) gives $((2d-1)\sqrt p+1)/d$.

Let $B_s$ be **any** subset of the exponent residues, with
$M=|B_s|>sP^{-0.01}$. For each $x$ retain the $y\in B_s$ with
$f_x(y)\ge0$. Call $x$ ineffective on this edge if more than $3M/4$
survive. Since there is at most one zero, for each ineffective $x$
we have $\sum_{y\in B_s} f_x(y)\ge M/3$ for large $P$.
For the set $J$ of such $x$, Cauchy–Schwarz and the correlation bound
give

$$
(|J|M/3)^2\le M\sum_{y\bmod s}\left|\sum_{x\in J} f_x(y)\right|^2
\le M\left(s|J|+3\sqrt p\,|J|^2\right).
$$

As $M>P^{0.53}$, absorption gives $|J|\le18s/M\le18P^{0.01}$.
This remains valid after any earlier choices of other rows.

## 4. Adaptive restrictions

Start with all $B_s=\mathbb Z/s$. Call a column small when
$|B_s|\le sP^{-0.01}$. The following procedure describes a cover of
the exceptional integers. Each path uses the chosen integer $m$ to
select rows, but its terminal sets are recovered from the recorded
data alone.

1. If at least $E/2$ edges have small columns, stop in case S.
   There are $\gg S/L^3$ such columns by the row count.
2. Otherwise call a row eligible if it has at least $E/(4n_R)$
   neighbors that are not small, with $n_R$ the number of rows.
   At least $E/4$ edges from eligible rows go to such columns.
   Thus there are $\gg R/L^3$ eligible rows, each with
   $\gg S/L^3$ such neighbors.
3. If some eligible row $r$ has $x=m^2\bmod r$ effective on at least
   half of those neighbors, record $(r,x)$ and intersect each of its
   non-small neighboring sets with $\{y:f_x(y)\ge0\}$. Return to step 1.
   Otherwise stop in case R.

Each record cuts $\gg S/L^3$ sets by a factor at most $3/4$.
A column can undergo $O(L)$ such reductions before becoming small,
and there are $O(S/L)$ columns. Thus at most $O(L^3)$ records occur.
There are at most $(2P)^2$ possibilities per record, giving
$\exp(O(L^4))$ terminal descriptions, including $m\bmod h$.

* In case R, on each eligible row the actual $x$ must be ineffective
  on more than half of the current non-small neighbors. Double counting
  using §3 leaves at most $36P^{0.01}$ such $x$, hence at most
  $72P^{0.01}\ll RP^{-0.01}$ possibilities for $m\bmod r$.
* In case S, on each small column at most $2sP^{-0.01}$ root residues
  have their squares in $B_s$. For a given exceptional $m$, at most
  $\sqrt P$ columns can violate this restriction. Each violation needs
  a negative sign on an edge used in an update and hence a distinct
  witness prime. This is $o(S/L^3)$. Zero signs were retained throughout.

## 5. Larger sieve with missing constraints

For a fixed terminal description put $Z=R$ or $S$ accordingly.
There are $N\gg Z/L^3$ primes in $[Z,2Z]$, each with at most
$D\ll ZP^{-0.01}$ allowed root residues. Each of the $M$ exceptional
integers with this description meets at least $N/2$ restrictions.
For each prime and each allowed residue count how many of these
integers occupy it. Summing the squares of these counts gives at least
$M^2N/(4D)$ by Cauchy–Schwarz (empty sets can be padded with zero
counts). Diagonal pairs contribute at most $MN$. For a distinct pair,
the primes contributing all divide the nonzero difference of size
at most $T$, so there are at most $\log T/\log Z$ of them. Thus

$$
\frac{M^2N}{4D}\le MN+M^2\frac{\log T}{\log Z}.
$$

Since $N\log Z/D\gg P^{0.01}/L^2\gg\log T$ with ratio tending
to infinity, this forces $M\le8D=O(P)$.
Summing over the descriptions finishes the claim.

The same proof gives the weaker $\exp(O((\log T)^\delta))$ bound
for every fixed $0<\delta<1$ using ordinary Bombieri–Vinogradov
in place of the short-interval theorem. Take
$L=(\log T)^{\delta/4}$ instead. Then there are only polynomially
many endpoints in $L$, and the remaining estimates still hold.
The splitting input (K) remains explicit in either version.

## Lean verification boundary

* [AdaptiveRowBound.row_bound](../../Yamamura/Research/AdaptiveRowBound.lean)
  proves the finite inequality $|J|M\le18|Y|$ of §3. It takes an integer
  array, diagonal sums of squares at most $|Y|$, off-diagonal inner
  products at most $U\ge0$, $18U\le M$ and restricted row sums at least
  $M/3$. Here one can take $U=\lceil 3\sqrt p\rceil$ for large $P$.
* [AdaptiveLargerSieve.larger_sieve_half](../../Yamamura/Research/AdaptiveLargerSieve.lean)
  gives the stronger finite bound $4D$ in §5. For inputs of diameter at
  most $H$ and $N$ distinct primes at least $b>0$, take integer
  $H,b,D$ with $H^{8D}<b^N$. Each input must meet at least half the
  restrictions, each allowing at most $D$ residues. The missing
  restrictions may vary by input.
* [BandTwoSquareclass.residue](../../Yamamura/Research/BandTwoSquareclass.lean)
  checks the local implication used in §6 of the dense graph supplement.
  The splitting estimate, prime supply, use of Weil's bound, adaptive
  cover, and asymptotic counts are paper arguments.

## Exact finite controls

Run `python3 Yamamura/Research/check_adaptive_two_factor.py` from the
repository root (Python 3.12.16, standard library). It enumerates all
edges $p=2rs+1$ with primes $17\le r\le43$, $47\le s\le450$,
$r,s\mid\operatorname{ord}_p(2)$, $2p\le154^2$ and
$(21\cdot154/20)^2<3p$. For these 13 edges it compares all 66,785 odd
root residues modulo each $p-1$ with direct exponentiation and checks
5,984 off-diagonal inner products and the one-zero bound (seven zeros).
The negative test counts for $m=155,157,159,161$ are $6,7,7,4$.

For odd $1\le m\le511$ it also checks the update/stop invariants with
two finite cutoffs, $3/4$ and $1/10$ in place of $P^{-0.01}$. These
exercise cases S and R respectively, with maximum path lengths 4 and 8.
Only the four roots above are asserted to be in the common band.
Finally 245 synthetic residue systems with missing restrictions check
the two collision inequalities. These controls test the finite
arithmetic, without asserting that the asymptotic constants apply in
these ranges or testing the analytic hypotheses.
