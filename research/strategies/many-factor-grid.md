# Simultaneous conductor signs and recovery of surviving degrees

[Prime roots #870](https://github.com/porarrirr/yamamura-conjecture/issues/870) ·
[Composite roots #871](https://github.com/porarrirr/yamamura-conjecture/issues/871) ·
`grid-exceptions`. Mathematical proof candidate. The finite Lean statements and
the external analytic inputs are specified below.

## 1. Claim

Write $F_n=1+\sum_{j=1}^n Z^j/j$, $D_n=\operatorname{disc}(F_n)$. Let
$B=\lceil\log_2\lceil\log_2 X\rceil\rceil$. With absolute implied constants put

$$
 T(X)=\exp\!\left(B\,\exp(O(\sqrt{\log B}))\right).
$$

For sufficiently large $X$ the following claims use the splitting estimate (K)
in §2. Logs without a subscript are natural.

1. At most $T(X)$ odd roots $m\le X$ satisfy
   [`OddSquare.Residual`](../../Yamamura/Research/OddSquareReduction.lean).
   This bounds the number of failures of the symmetric group conclusion on odd
   squares with $3\le m\le X$. A **superset** of the residual roots, including
   both prime and composite roots, can be enumerated in $T(X)$ bit operations.
2. For a block $X\le n\le 1.1X$ one can choose a set $\mathcal P$ of common
   second-band primes, all in $(P,2P]$ with
   $P=\exp(B\exp(O(\sqrt{\log B})))$ and $|\mathcal P|\ge P^{0.53}$.
   Given arbitrary signs $\sigma_p$ and a fixed rational $0<\epsilon\le1$,
   all integers in that block satisfying
   $$
     \left|\sum_{p\in\mathcal P}\sigma_p
     \chi_p(3(2^n+1))\right|\ge\epsilon|\mathcal P|                         \tag{1}
   $$
   can be listed **exactly** in $T(X)$ bit operations, allowing dependence on
   $\epsilon$. Here $\chi_p$ is the Legendre symbol, zero included.
   The same bound holds for the count alone.
3. For any prescribed rational squareclass the full integer conductor product
   at odd degrees $1<n\le X$ belongs to that class at most $T(X)$ times.
   Section 7 gives a consequence for small twists of the discriminant.
4. **Joint signs (§9).** For all but $T(X)$ odd degrees in the block,
   cumulative conductor products at the same degree with cofactors
   up to $\lfloor L/1000\rfloor$ are independent modulo the small
   conductors. Every choice of signs on up to $k$ of the large columns
   has relative frequency $1+O(2^{-2k})$ times the uniform probability.
   This uses a common exceptional set for products of shifted powers.
   It extends the single-exponent count, also obtained independently
   in [#962](https://github.com/porarrirr/yamamura-conjecture/pull/962).

In particular $T(X)\le \exp(O_\epsilon((\log\log X)^{1+\epsilon}))$ for
**each** fixed $\epsilon>0$. The constants and onset make this an asymptotic
bound. A finite bank can still admit an individual degree. No claim is made
that the residual set is empty.

[The dense pairs in #927](https://github.com/porarrirr/yamamura-conjecture/blob/dc922d2ccb73d04f82a785f30f0129308f90729d/research/strategies/dense-two-factor-band2.md)
and [the signed tables in #945](https://github.com/porarrirr/yamamura-conjecture/blob/e8db6763b0f1adc659a99559a061c175aec15cbc/research/strategies/signed-band-concentration.md)
give an exponent $O(B^2)$. The latter avoids (K) and treats a larger bank
relative to its own $P$. We use (K), with a growing number of components.
On $d$ sides, $t$ vertices per side support up to $t^d$ checks. Removing
one check costs only $d t^{d-1}$ neighbours in the error estimate. This
allows many more checks than the logarithm of the reciprocal discrepancy.
A prefix of one successful joint labelling then gives short lists over many
different primes. We never posit independence of residues of the input.

## 2. A dense table with a growing number of axes

Take integer $X$, and set

$$
 k=\lfloor\sqrt{\log_2 B}\rfloor,\quad d=k+1,\quad
 L=B\,2^{100k},\qquad P=2^L,\qquad J=L^3 .
$$

We use $L$ for a bit length, so $\ell=\log P=L\log 2$.
Here $k\to\infty$, $2^{O(k)}=L^{o(1)}$, $2^{O(k^2)}=L^{O(1)}$ and
$\log X=P^{o(1)}$ grows faster than any fixed power of $L$.
For $A=\log(X/2)$ use all intervals

$$
 I_e=(\exp((A-\log(5/4))/e),\exp(A/e)],\qquad
 5P/4\le \exp(A/e)\le 7P/4,\qquad e\in\mathbb Z_{>0}.
$$

They are disjoint since $A>(e+1)\log(5/4)$. They lie in $(P,2P]$
for large $X$. There are $\asymp A/L^2$ intervals of length
$\asymp PL/A=P^{1-o(1)}$, of total length $W\asymp P/L$.
Each prime $p$ in the union has $2p^e\le X$ and $3p^e>1.2X$.

The desired table has sides consisting of primes in dyadic intervals
$(R,2R]$. For $1\le i\le k$ only use whole dyadic intervals in

$$
 \mathcal R_i=(P^{a_i},P^{2a_i}],\qquad a_i=2^{-i}/100 .
$$

Use the same notation for the union of these whole bins. For the last
side take a dyadic bin meeting $(P^{0.54},2P]$. Write $r_i$ for a
vertex on side $i$ and $s$ for a vertex on the last side. We seek
one fixed $h$ and, on a proportion at least $\rho=2^{-40k}$ of all
tuples, a prime in the union of the $I_e$ of the form

$$
 p=1+h j r_1\cdots r_k s .                                                  \tag{2}
$$

The $d$ vertex primes on that tuple must be simple factors of $p-1$
and divide $\operatorname{ord}_p(2)$. Select one $j$ per tuple. All $j$
must divide a common $\Lambda$ with $\log\Lambda=o(L)$.

### External input for the small factors of the order

For $P^{a_k}<r\le P^{0.01}$ prime we use

$$
 \#\{P<p\le2P:\ p\text{ prime},\ r\mid p-1,\ 2^{(p-1)/r}\equiv1\bmod p\}
 \ll \frac{P}{r(r-1)\ell}+P^{31/32}.                                      \tag{K}
$$

Here is the precise dependence. These are completely split primes in
$K=\mathbb Q(\zeta_r,2^{1/r})$ by reduction of $Z^r-2$.
The degree is $r(r-1)$ by Eisenstein over a prime above 2.
The cyclotomic discriminant and that of the relative power basis give
$\log|D_K|\ll [K:\mathbb Q]\log(2r)$.
Use the zero-free half-plane of
[Cureton–Thorner, Theorem 1.1](https://hexagonmath.org/2610.00200v2)
in [the smooth prime-ideal estimate, Lemma 9.2](https://mathcommunity.github.io/oai-math-revised/papers/Primitive-roots-for-every-admissible-integer-base-October-4-2026/primitive-roots-all-integer-bases.pdf#page=61)
with width $1/32$ and a fixed nonnegative smooth compactly supported
majorant of $1_{[1,2]}$. The weighted sum is
$\ll P+P^{31/32}(\log |D_K|+[K:\mathbb Q])$. A split prime contributes
at least $[K:\mathbb Q]\ell$, proving (K) with a uniform constant.
Proposition 2.2 of that manuscript alone has too short a range in $r$.
These inputs have not been integrated into the Lean project.

### Marking several primes

Let $\mathcal J$ be the integers $J\le j<2J$ divisible by a product
of four different primes in $[L^{0.6},L^{0.7}]$. Each such $j$ divides
$\Lambda=\operatorname{lcm}(1,\ldots,\lceil 2L^{0.7}\rceil)^5$ since
the remaining factor is at most $2L^{0.6}$. By Mertens, summing
$J/(b_1b_2b_3b_4)+O(1)$ gives $\gg J$ choices, with bounded multiplicity
since a $j$ has at most five prime factors this large for large $L$.
The total rounding error is $O(L^{2.8})$. Thus
$\sum_{\mathcal J}1/\varphi(j)\asymp1$, the upper bound following by
expanding $j/\varphi(j)=\sum_{v\mid j}\mu^2(v)/\varphi(v)$.

Mark tuples $(p,j,r_1,\ldots,r_k)$ with $p$ in our union and
$f=j\prod r_i\mid p-1$. Put

$$
 \mu_i=\sum_{r\in\mathcal R_i\ {\rm prime}}1/(r-1),\qquad
 H=\sum_{j\in\mathcal J}1/\varphi(j)\prod_{i=1}^k\mu_i .
$$

Uniformly $\mu_i=\log 2+o(1)$ since $a_k L\to\infty$ and the omitted
end bins cost $O(1/(a_k L))$. In particular $1/2<\mu_i<4/5$ and
$H\gg2^{-k}$.

We detail the uniformity of the prime counts. Use
[Perelli–Pintz–Salerno, pp. 529–531](https://www.numdam.org/article/ASNSP_1984_4_11_4_529_0.pdf)
with short-interval exponent $0.99$ and level exponent $0.48<0.99-1/2$.
Split each $I_e$ into pieces of length at most $P^{0.99}$ including a
possible final piece. Their left endpoints are comparable to $P$ and
there are $O(W/P^{0.99})$ pieces. This gives, for moduli at most
$P^{0.46}$, a summed progression error for Chebyshev weights on the union
$O_D(W/L^D)$ for every fixed $D$. Removing prime powers costs
$O(P^{0.46+1/2}L^2)$ even before using the congruence. We may use
multiplicities $2^{O(k^2)}L^{O(1)}$ by increasing the fixed $D$.
Indeed, a modulus $\le 2P$ has at most $2/a_i$ choices of a prime in
$\mathcal R_i$, hence at most $2^{O(k^2)}$ choices even for two markings,
at most $2J$ choices of $j$, and a specified leftover prime power is
determined by division. All such losses are bounded by a fixed power of
$L$. The number of markings is therefore $(1+o(1))HW/\ell$ and their
total $\log(p-1)$ weight is $(1+o(1))HW$.

### Retaining one large prime

Here are the log weights normalized by $HW$. The estimates adapt
[#927 §2](https://github.com/porarrirr/yamamura-conjecture/blob/dc922d2ccb73d04f82a785f30f0129308f90729d/research/strategies/adaptive-two-factor-band2.md).

* The contribution of $f$ is at most $0.021+o(1)$ since
  $\sum 2a_i<0.02$ and $j<2J$.
* For prime powers $u^b\le P^{0.437}$ dividing $(p-1)/f$, use the
  preceding progression bound with $fu^b\le P^{0.46}$,
  $\varphi(fu^b)\ge\varphi(f)\varphi(u^b)$ and
  $\sum_{u^b\le Y}(\log u)/\varphi(u^b)=\log Y+O(1)$.
  The cost is $\le0.437+o(1)$.
* Larger powers with $b\ge2$ contribute $o(1)$. Split at $u=P^{0.437/2}$
  and sum $2P/u^b$ to get $O(P^{1-0.437/2})$ before log weights and
  the polynomial-in-$L$ multiplicity.
* For $P^{0.437}<u\le P^{0.54}$ prime use
  [Montgomery–Vaughan, Theorem 2](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)
  in each $I_e$ for the progression $1\bmod fu$. For $v=\log u/\ell$
  the denominator logarithm is at least $(0.974-v-o(1))\ell$ since
  $|I_e|\ge P^{0.995}$ eventually. Partial summation bounds the cost by
  $2\int_{0.437}^{0.54}(0.974-v)^{-1}dv+o(1)$.

Their sum is $<0.90$ for large $X$. Thus $\gg HW/\ell$ markings have
a prime $s>P^{0.54}$ dividing $p-1$, necessarily unique and simple.
If $s$ misses the order then $p$ divides some $2^b-1$ with
$b\le2P^{0.46}$, costing $O(P^{0.92})$ primes by product size.
Repeated marked primes cost $O(P^{1-a_k})$ by summing $2P/u^2$.
By (K), marked primes missing from the order cost at most
$O(P^{1-a_k}/\ell+P^{31/32+0.01})$ primes $p$.
Multiplying by $L^{O(1)}$ still gives $o(HW/\ell)$ in each case.

We must also control the loss in **distinct** pairs $(p,j)$.
Let $M(p)$ count choices of the marked tuple $(r_i)_i$ dividing $p-1$.
Apply the progression bound to the least common multiple of two
markings with the same $j$, at most $2JP^{0.04}$. Separating equal
and unequal primes in each coordinate gives

$$
 \sum_{p,j:\ j\mid p-1} M(p)^2
 \ll (W/\ell)\prod_i(\mu_i+\mu_i^2) \ll 2^k W/\ell,
$$

with the same ranges for $p,j$. Cauchy–Schwarz leaves
$\gg 2^{-3k}P/L^2$ distinct retained pairs. Using only the largest
possible multiplicity here would lose $2^{O(k^2)}$ in density.

## 3. Controlling repeated multipliers

For $v\le2P/J$ let $w(v)$ count the retained pairs with $p=1+jv$.
We recall the overlap estimate of [#927 §§2–3](https://github.com/porarrirr/yamamura-conjecture/blob/dc922d2ccb73d04f82a785f30f0129308f90729d/research/strategies/dense-two-factor-band2.md)
to specify why the change in $\mathcal J$ and $P$ is harmless.

For distinct $j,j'\in[J,2J)$ the real set of $v$ placing both numbers
in the union has $O(A/L^2)$ components by the number of endpoints.
Its length is $O(P/(JL^2))$. In fact, for $z=\log(1+jv)$ and
$c=\log(j'/j)$ we need

$$
 \|A/z\|\ll 1/L,\qquad
 \|A/(z+c)-A/z\|\ll1/L,
$$

where $\|\cdot\|$ is distance to the nearest integer.
Replacing $\log(1+j'v)$ by $z+c$ costs $O(1/P)$ in the log.
On an interval of bounded length the second phase has monotone
direction and derivative of size $\asymp A|c|/L^3\to\infty$ uniformly
since $1/(2J)\le |c|\le\log 2$. Its near-integer set has length
$O(1/L)$ in $O(1+A/L^3)$ pieces. The first condition takes
$O(y/L+L/A)$ of a piece of length $y$, by the same argument with
derivative $\asymp A/L^2$. Sum and use $dv/dz\ll P/J$.

Cover the original components by intervals of length
$N=\lfloor P^{0.95}\rfloor$ with total length $O(P/(JL^2))$,
since $AJ=P^{o(1)}$. Write $F(b)=\prod_{u\mid b,\ u\ \rm prime}(1+2/u)$.
At primes $u\le N^{1/16}$ away from $2jj'(j-j')$ the two primality
conditions avoid two distinct classes. The arithmetic large sieve
at level $\sqrt N$ bounds the count in each interval by
$O(N F(jj'|j-j'|)/L^2)$. Indeed the denominator includes the sum of
$\prod_{u\mid b}2/u$ over squarefree $b\le\sqrt N$ supported on the
indicated primes. The unrestricted product is
$\gg(\log N)^2/F(jj'|j-j'|)$, and the expected $\log b$ under the
normalized product weights is at most $(\log N)/8+O(1)$ by Mertens.
Thus at least half survives the cutoff. Expanding $F(b)^3$ gives
$\sum_{b\le 2J}F(b)^3\ll J$ by convergence of $\prod_u(1+O(1/u^2))$.
Hölder on $j,j',|j-j'|$ bounds the sum of the correction factors
by $O(J^2)$. The diagonal is $O(P/L^2)$ by applying the progression bound with
moduli $j$ and summing $W/(\ell\varphi(j))$ over $j\in\mathcal J$. Consequently

$$
 \sum_v w(v)^2\ll P/L^2+PJ/L^4,\qquad
 \#\{v:w(v)>0\}\gg 2^{-6k}P/J .
$$

For each such $v$ keep one representation $v=h r_1\cdots r_k s$ and
its $j$. Place the tuple in the table for that $h$ and its specific
$d$ bins. A cell cannot be reused since $v$ is determined by the cell
and $h$. Within a table even the test primes are distinct since
$j<2J<P^{a_k}$ and the vertex ranges are disjoint.

The sum of table sizes is bounded above by
$$
 \frac{2P}J\prod_{\rm sides}
 \left(\sum_{R\ {\rm on\ side}}\frac{\pi(2R)-\pi(R)}{R}\right)
 \le \frac{2P}J\,16^d .
$$
For fixed bins there are at most $2P/(J\prod R)$ choices of $h$.
Each parenthesis is $\le16$ by the prime number theorem using that
$\log R$ ranges over a factor of at most three with step $\log 2$.
Thus a table of density at least $\rho=2^{-40k}$ exists for large $X$.
Every side is nonempty and its size is $\asymp R/\log R$ with
absolute constants. In particular the number of occupied cells is
at least $\rho$ times the size of the last side, hence at least
$P^{0.53}$. Use their primes as $\mathcal P$.

## 4. One cell against arbitrary functions missing a variable

Fix $n\bmod h\Lambda$. At each vertex prime $q$ the label is
$x_q=n\bmod q$. For a cell (2), $hj$ is coprime to its vertex primes.
CRT modulo $p-1$ gives
$$
 2^n=a b_1^{x_1}\cdots b_k^{x_k}g^y
 \quad\text{in }\mathbb F_p^\times,\qquad
 \operatorname{ord}(b_i)=r_i,\quad \operatorname{ord}(g)=s .
$$
Here $y$ denotes the label at $s$, $a$ is fixed by $n\bmod hj$,
and the generators are 2 raised to the CRT idempotents. These orders
use the simplicity and divisibility proved in §2. No independence
assumption is needed on the actual labels of $n$.

For the next estimate average instead over **all** independent uniform
labels at the vertices of this cell. Let
$f=\sigma_p\chi_p(3(1+a b_1^{x_1}\cdots b_k^{x_k}g^y))$.
Against a product $U$ of any number of real functions bounded in
absolute value by one, each omitting at least one of the $d$ variables,
$$
 |\mathbb E fU|\le
 \left(\sum_{i=1}^k r_i^{-1}+
       \frac{(2^k+1)\sqrt p}{s}\right)^{1/2^k}.                          \tag{3}
$$

Group the factors by one omitted variable each. To eliminate the group
missing $x_1$, average over $x_1$ first, square by Cauchy–Schwarz
in all other variables, and duplicate $x_1$ independently. Repeat
for $x_2,\ldots,x_k$. The product assigned to the group missing $y$
now has no dependence on $y$ and absolute value at most one.
This bounds the $2^k$-th power of the original mean in absolute value
by the average over the pairs $x_i^0,x_i^1$ of
$$
 \left|\mathbb E_y\prod_{\omega\in\{0,1\}^k}
       f(x_1^{\omega_1},\ldots,x_k^{\omega_k},y)\right|.
$$
Coincidences $x_i^0=x_i^1$ cost at most the first sum. Otherwise
the $2^k$ coefficients multiplying $g^y$ are distinct by the coprime
orders. Pull the average over the order-$s$ subgroup back by
$z\mapsto z^{(p-1)/s}$ on $\mathbb F_p^\times$. The polynomial is
a product of $2^k$ separable binomials of degree $(p-1)/s$ with
disjoint nonzero roots. The
[Weil bound for quadratic character sums](https://people.cs.uchicago.edu/~laci/reu02/paley.pdf),
including the cost of deleting zero, gives (3).

For the indicator of a passing sign $f\ge0$, subtract $1/2$ first.
The difference is $(f+1_{f=0})/2$. With other coordinates fixed
there is at most one zero in $y$, so this also gives a discrepancy
bound, including zeros. For both versions one may use
$$
 \Delta=2^{-L/(400\cdot4^k)}                                               \tag{4}
$$
for large $X$. Indeed $r_i>P^{1/(100\cdot2^k)}$, $s>P^{0.54}$
on each occupied cell, and $\sqrt p\le\sqrt{2P}$.
The prefactors and the extra $1/s$ are absorbed since $L/4^k\to\infty$.

## 5. Relative error on a sampled grid

Select $t$ distinct vertices uniformly without replacement from each
side, independently across sides, in order. Take
$$
 t=2^{\lfloor(\log_2 L)/k\rfloor-6},
 \qquad L/128^k<t^k\le L/64^k .
$$
There are enough vertices since $\log t=O(\sqrt{\log B})$ and the
smallest bin begins above $P^{a_k}/2$. Denote the set of occupied
cells on this grid by $G$, with $e_G=|G|$. Each cell meets at most
$D=d t^k$ other cells. Two different cells cannot meet at every vertex.

Use nonnegative weights $w_i\le1$ depending only on the vertices of
cell $i$. Assume $w_i-a$ has discrepancy at most $\Delta$ as in (3)
for a common $0\le a<1$. For $S\subseteq G$ let
$M(S)=\mathbb E\prod_{i\in S} w_i$ over independent uniform labels
at **all** selected vertices. If $i\notin S$ and $R$ consists of
the cells of $S$ disjoint from $i$, then
$$
 M(S\cup\{i\})\le a M(S)+\Delta M(R).                                      \tag{5}
$$
Freeze the labels outside $i$. On that fibre, the $R$ factors are
constant and nonnegative. Each remaining factor omits at least one
variable of $i$. Apply (3)–(4) and average the constant product.
This retains the saving for the disjoint tests.

If $a<b<1$ and $\Delta\le(b-a)b^D$, induction on the number of
cells in (5) gives $M(G)\le b^{e_G}$. Indeed $|R|+D\ge |S|$,
so $a b^{|S|}+\Delta b^{|R|}\le b^{|S|+1}$.
For every fixed such $a,b$, the slack holds eventually since
$d L/64^k=o(L/4^k)$. This step would fail with an absolute error
charged against the number of cells on the entire grid.

* For simultaneous nonnegative signs use $w_i=1_{f_i\ge0}$,
  $a=1/2,b=7/8$. The proportion of successful labellings is at most
  $(7/8)^{e_G}$.
* For (1) try both global signs. Put $\lambda=\epsilon/8$,
  $w_i=(1+\lambda f_i)/(1+\lambda)$, $a=1/(1+\lambda)$ and
  $b=(1+\lambda^2)/(1+\lambda)$. The discrepancy is still at most
  $\Delta$. Whenever $\sum_{i\in G} f_i\ge(\epsilon/2)e_G$,
  $\prod_{i\in G}(1+\lambda f_i)\ge
   \exp((\lambda\epsilon/2-\lambda^2)e_G)$
  by $\log(1+x)\ge x-x^2$ for $|x|\le1/8$.
  Since the mean of the product is at most $(1+\lambda^2)^{e_G}$,
  the successful proportion is at most
  $\exp(-(\lambda\epsilon/2-2\lambda^2)e_G)$.

For a degree passing all tests, $\mathbb E_G e_G\ge\rho t^d$,
so at least a $\rho/2$ fraction of grids have $e_G\ge\rho t^d/2$.
For an input satisfying (1), choose the orientation making the sum
positive. Under the random grid the expected value of
$\sum_{i\in G} f_i-(\epsilon/2)e_G$ is at least
$\epsilon\rho t^d/2$ by equal inclusion probabilities. Since the
variable is at most $t^d$, on a fraction at least $\epsilon\rho/4$
its value is at least $\epsilon\rho t^d/4$. In particular the actual
labelling is successful there and $e_G\ge\epsilon\rho t^d/4$.

Thus, in either application, each target input has a fraction
$\gg_\epsilon \rho$ of grids on which it belongs to a list $V_G$ of
successful joint labellings of size at most
$$
 |V_G| \le \exp(-c_\epsilon\rho t^{k+1})\prod_{q\ {\rm selected}} q
 < \prod_{q\ {\rm selected}} K(q),
 \qquad K(q)=\left\lceil\frac{q}{U^{20}}\right\rceil,\quad
 U=\lceil\log_2 X\rceil .                                                   \tag{6}
$$
Here $c_\epsilon>0$ is fixed. For the strict inequality use
$\rho t^k> B\,2^{53k}$ and $20d\log U=O(d B)$.
For simultaneous nonnegative signs all constants are absolute.

## 6. Recovery and counting

We give both a counting argument and an algorithm. They use the same
short lists and need no estimate on how the input integers are distributed
modulo a joint product of sampled primes.

Fix the vertex order by side and draw position. Given any word in $V_G$,
read its $dt$ coordinates in order. At a step with $C>0$ remaining
completions, keep the labels at that vertex $q$ with strictly more than
$C/K(q)$ completions. There are at most $K(q)$ such symbols. Some step
keeps the actual symbol. Otherwise the final count is at most
$|V_G|/\prod K(q)<1$, contradicting the presence of the word.

For a given successful input there is some position accounting for a
fraction $\gg_\epsilon\rho/(dt)$ of **all** grids. Freeze all other
vertex choices by averaging. Conditional on these choices the missing
prime is uniform among unused vertices of its side. Thus, writing
$(Z,2Z]$ for that side, for at least a fraction
$\gg_\epsilon \rho/(dt)$ of all its primes the input has the selected
residue. Indeed the $t-1$ exclusions are negligible compared to the side
size. The fixed prefix consists only of earlier vertices, whose residues
for this input are unchanged as the missing prime varies. One must
try the prefix as well as the position and the remaining vertices.
This produces one trial with a list $A_q$ of at most $K(q)$ residues
for each $q$, hit at a fraction at least $1/U$ of all those primes
for large $X$. Use the empty list for an unavailable vertex, a grid
not meeting the size test in (6), or an impossible prefix.
The inequality $\rho/(dt)\gg_\epsilon 1/U$ follows by taking logarithms.

**Description cost.** Try all classes modulo $h\Lambda$, both orientations
if needed, all positions, the other vertices and the prefix symbols.
For each missing vertex, form the joint list by enumerating its grid
labels and checking the conditions, then project it by the preceding
rule. The product of the upper endpoints of the $d$ bins is at most
$4P^{1.02}$, so the number of ordered grids, the labels on one grid
and all prefix choices are each $\exp(O(tL))$. There are
$\exp(O(L))$ frozen classes. The table can be found by enumeration
in $P^{O(1)}$ time. One may loop over $p,j$ and factorizations of
$(p-1)/j$, retaining one choice per $v$ and then the densest table.
There are at most $L^{O(1)}$ markings per prime. All bin and window
tests can be made by integer powering, including the rational powers
of $P$. Even trial division is sufficient. For exact parameters take
$k=\lfloor\sqrt{\lfloor\log_2 B\rfloor}\rfloor$ and compute the floor
in $t$ with bit lengths. Hence this whole cost has the claimed order
since $tL=B\exp(O(\sqrt{\log B}))$.

**Counting without interpolation.** In a trial let $N$ be the number
of primes in the bin, $M=\lceil 2Z/U^{20}\rceil$ and $H_0$ the number
of inputs hitting at least $N/U$ lists. Sum the occupied counts in
the allowed residue classes, then use Cauchy–Schwarz. Distinct inputs
in the block can agree at only $O(U)$ primes, by their difference.
Thus
$$
 H_0^2N/(U^2 M) \le H_0 N+O(H_0^2 U).
$$
Since $N/M\gg U^{20}/L$, this gives $H_0\ll U^2 M$.
Summing over the trials proves the counting assertion.

**Listing.** We include the cost of recovering integers, following the
[CRT list decoding argument](https://web.cs.ucla.edu/~sahai/work/web/2000%20Publications/GSS00.pdf)
used in [#945 §5a](https://github.com/porarrirr/yamamura-conjecture/blob/e8db6763b0f1adc659a99559a061c175aec15cbc/research/strategies/signed-band-concentration.md).
Let $D_0=\lceil Z/U^{10}\rceil$ and $A_0$ be the product of the $N$
primes. At each prime use a monic polynomial of degree $M$ vanishing on
its list, padding with powers of the variable. Combine by CRT into a
monic integer polynomial $H$ with lower coefficients in $[0,A_0)$.
Use the basis
$$
 A_0 Y^j\quad (0\le j<M),\qquad H(Y)Y^j\quad(0\le j\le D_0-M)
$$
with coefficient coordinate $j$ multiplied by $(2X)^j$.
The determinant is $A_0^M(2X)^{D_0(D_0+1)/2}$. By
[Lenstra–Lenstra–Lovász](https://doi.org/10.1007/BF01457454) obtain a
nonzero polynomial $J_0$ in their integer span with
$$
 \log \max_{|y|\le 2X}|J_0(y)|
 \ll D_0\log X+ MZ/D_0\ll Z/U^9.
$$
Indeed the scaled Euclidean norm is at most $2^{D_0/4}$ times the
$(D_0+1)$-st root of the determinant, $\log A_0\ll Z$, and evaluation
loses at most $\sqrt{D_0+1}$. The product of the hit primes divides
$J_0(n)$ and has log $\gg Z/U$. Hence $J_0(n)=0$. Factor over the
rationals and keep the integer roots in the block. Dimensions and
coefficient bit lengths are $P^{O(1)}$. This proves the same bit bound.
Take the union, deduplicate, and check the requested test on each output.
For (1) check the exact signed sum. For the residual superset keep odd
squares with the stated prefix and dyadic restriction and no negative
sign in $\mathcal P$. Checking the signs at **all** second-band primes
is not part of this algorithm.

Geometric blocks cover the range up to $X$ at a cost $O(\log X)$.
One may start each integer block at $x$ and the next at
$\lfloor 1.1x\rfloor+1$. For the root bound apply the result up to
$X^2$ and take integer square roots. Bounded initial ranges can be
included in full in the superset. Equivalently, for small parameters
use direct enumeration on a block if a required density or size
inequality fails. For the eventual description argument one can
explicitly check the counts of successful labels on every sampled
grid against the product of its budgets and use the elementary
thresholds above for the proportion of grids and hits. This is an
asymptotic algorithm claim, without an optimized numerical onset.

## 7. The actual discriminant

For odd $n>1$ let $W_n$ be the integer conductor product of
[TruncatedLogConductorProduct](../../Yamamura/Research/TruncatedLogConductorProduct.lean).
Its squareclass is $[(-1)^{(n-1)/2}nD_n]$. In the second band it
reduces modulo $p$ to a nonzero square times $(2^n+1)/3$ by the
two-term reduction, including $p\mid n$. See also
[the odd-degree calculation in #945](https://github.com/porarrirr/yamamura-conjecture/blob/e8db6763b0f1adc659a99559a061c175aec15cbc/Yamamura/Research/SignedBandProduct.lean).
For a fixed squarefree representative $c$ of $[W_n]$, choose
$\sigma_p=\chi_p(c)$ if nonzero and 1 otherwise. The signed test is
nonnegative at every edge since $W_n=c z^2$ for an integer $z$.
The simultaneous version of §§4–6 applies, independently of the
representative's height. This proves Claim 3. Alternatively zeros require
$s\mid n$ and occur at a negligible fraction of the edges by the
number of such last vertices and the table density.

There is a useful **additional** consequence when one uses the external
Dirichlet GRH input of [#872](https://github.com/porarrirr/yamamura-conjecture/issues/872)
in its usual analytic formulation. We only need the following estimate for a
fixed smooth nonnegative $g$ supported in $(3/4,9/10)$ with integral 1 and
primitive nonprincipal quadratic characters of conductor $f$:
$$
 \bigg|\sum_j \Lambda_{\rm vM}(j)\chi(j)g(j/X)\bigg|
 \ll_g \sqrt X\log(2f).                                                      \tag{7}
$$
Here $\Lambda_{\rm vM}$ is the von Mangoldt function. In the smooth
explicit formula the zero terms are $X^\rho\widehat g(\rho)$ with
$\widehat g$ the Mellin transform. Sum the rapid decay on each unit
height interval using the zero count $O(\log(2f(2+|t|)))$ and
$\Re\rho=1/2$. Shifting to $-1/2$ costs $O_g(X^{-1/2}\log(2f))$ by
the functional equation, and a possible trivial zero at 0 costs $O_g(1)$.
This bridge is not a checked Lean declaration. Only this paragraph
and its consequences below use (7).

There is an absolute $\eta>0$ such that for each fixed rational
squareclass $[c]$, at most $T(X)$ odd degrees $1<n\le X$ satisfy
$$
 [D_n]=[c b_n],\qquad 0<|b_n|\le \exp(\eta\sqrt n),
 \quad b_n\in\mathbb Z .                                                     \tag{8}
$$
Indeed compare any two solutions in one block with lower end $x$.
The ratio of the $W_n$ has a signed squarefree representative $v$
of size at most $(1.1x)^2\exp(2\eta\sqrt{1.1x})$. At every prime
$3x/4<p<9x/10$ both products are square units since in this first
band only the degree-$p$ monomial survives and the geometric polynomial
has even degree and constant term one. Thus if $v\ne1$ its primitive
quadratic character of conductor at most $4|v|$ equals 1 there.
The left side of (7) with $X=x$ is then $(1+o(1))x$ by the prime
number theorem, the prime powers costing $o(x)$. The right side is
smaller for sufficiently small $\eta$ and large $x$. Therefore all
solutions in that block share one $[W_n]$ and the uniform count
applies. No enumeration of the unknown twists was needed.

For $c=1$, the prime number theorem on the product of primes gives
a constant $\eta'>0$ such that, outside $T(X)$ exceptions, each
odd $1<n\le X$ has **an odd valuation of $D_n$ at some prime
$p>\eta'\sqrt n$**. In particular on odd squares $n=m^2$ this is
an odd valuation of the full product above $\eta' m$.
The prime giving the valuation need not be one of the grid primes.
The exceptional bound still permits a single residual root of any size.

## 8. Verification and limits

* [GridSieve](../../Yamamura/Research/GridSieve.lean) proves (5)
  by grouping fibres, and the neighbour-dependent induction for arbitrary
  nonnegative weights given the local bound. [GridRecovery](../../Yamamura/Research/GridRecovery.lean)
  proves the prefix and list-size statements for finite sets and arbitrary
  reading order. [ResidualGrid](../../Yamamura/Research/ResidualGrid.lean)
  connects these to `OddSquare.Residual` via the actual modular powers,
  with the common band, period, exponent representation, local bound
  and size inequality explicit. The finite implication works at any scale.
* Sections 2–4, the sampling and asymptotics, interpolation, §7
  and the simultaneous result of §9 are paper arguments. The hypotheses of `residual_list` are not claimed
  to have been discharged for every block in Lean.
* The first remaining pointwise goal is to rule out a square discriminant
  at every residual odd square among the output degrees. A short list
  can contain the actual degree. The two controls below demonstrate this.

Run from the repository root with Lean 4.36.0 and Python 3.12.16.

```sh
lake build Yamamura.Research.ResidualGrid
python3 Yamamura/Research/check_many_factor_grid.py
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/grid-report.json
```

The standard-library script uses the complete $2\times2\times2$ grid
with sides $\{3,5\},\{7,11\},\{13,17\}$. It verifies the eight primes,
order factors and common second band at exponent 2. It freezes the
cofactor residues separately at each actual degree. In each run it
enumerates all 255,255 labels, checks all 276,480 pairs of an outside
fibre and a subset of the six neighbours, then all 256 joint mass bounds
with $a=1/2,b=7/8,D=6$. It uses the **measured** discrepancy and
budgets $K(q)=q-1$. These small primes do not have the asymptotic
sizes assumed in §2. The prefix rule is replayed on every accepted word.

| Odd root $m$ | Largest one-sided error | Accepted words | First hit for actual $m^2$ | Independent detector $(p,e)$ |
| --- | ---: | ---: | --- | --- |
| $1816503$ (composite) | $5/102$ | 1,012 | residue 5 on a list of 2 modulo 11 | $(107,6)$ |
| $1816523$ (prime) | $9/182$ | 853 | residue 4 on a list of 1 modulo 5 | $(257,5)$ |

Both roots are in the third quarter above the checked prefix. Both pass
this entire grid. Both fail another second-band test, so neither satisfies
`Residual`. The additional search tests odd primes in increasing order up
to 100,000, stopping at the first witness.

## 9. Simultaneous affine exponents and signs at one degree

This extension is part of the paper candidate `grid-exceptions`.
The contemporaneous [#962](https://github.com/porarrirr/yamamura-conjecture/blob/28a05b48cb36bd474bb80b34159f32a9d5979a16/research/strategies/sparse-band-decoding.md)
obtains the same order of magnitude for **one** exponent and fixed bias
by trimming samples in a sparse table. Our dense construction uses
multipliers and keeps the complete induced grid. We now allow products
on a growing family of shifted and scaled exponents, with decaying bias.
[The scaled products of #961](https://github.com/porarrirr/yamamura-conjecture/blob/598b7d68e9e8a08f4b8302d7f82bd30b40784c9b/research/strategies/scaled-divisor-signs.md)
motivate the use of a primitive root of unity at a largest multiplier.
Here distinct affine forms may even be rational multiples of one another.

### A single exceptional set

Keep the common bank $\mathcal P$ for a block $[X,1.1X]$. Put
$R_*=\lfloor P^{1/100}\rfloor$ and $\epsilon_*=2^{-3k}$.
Let the available forms be all $u(Y)=aY+c$ with integers
$1\le a\le R_*$ and $|c|\le R_*$. Negative exponents of 2 in a finite
field are interpreted using the inverse. The following families may be
specified before examining the integers $x$.

* At most $\exp(O(tL))$ nonempty sets $\mathcal U$ of distinct available
  forms, each of size at most $tL$. This includes **all** sets of size
  at most $t$ as well as all nonempty subsets of each of $\exp(O(tL))$
  specified catalogues of size $\le tL$.
* At most $\exp(O(tL))$ sign vectors $\sigma$ on $\mathcal P$.
  The exceptional set may depend on these families.

Except for at most $T(X)$ integers $1\le x\le 2X$,
**simultaneously for all the specified choices**, one has
$$
 \left|\frac1{|\mathcal P|}\sum_{p\in\mathcal P}\sigma_p
       \prod_{u\in\mathcal U}\chi_p\big(3(1+2^{u(x)})\big)\right|
      <\epsilon_* .                                                        \tag{9}
$$
These exceptions can be listed in $T(X)$ bit operations, including
reading the families when given explicitly. The degree defining the
common band is not required to be the variable $x$.

### Proof

For a fixed set of forms discard cells having a vertex prime dividing
some $a$. There are at most $O(tL^2)$ such vertex primes. The minimum
side size is $\gg 2^{L/(100\cdot 2^k)}/L$, and the density is at least
$\rho$. Thus the proportion of cells lost among occupied cells is
$o(2^{-10k})$. If (9) fails, the oriented sum on the retained cells
exceeds $(\epsilon_*/2)$ times their number. Treat the discarded cells
as unoccupied, with density now at least $\rho/2$.

Fix $x\bmod h\Lambda$. In (3) each of the $2^k$ copies now has
a coefficient $A_\omega=a_0\prod b_i^{x_i^{\omega_i}}$ for $2^x$,
where $a_0$ is the frozen part. Outside the same coordinate coincidences,
$A_\omega/A_{\omega'}$ for $\omega\ne\omega'$ has nontrivial order
dividing $r_1\cdots r_k$. Before pulling back from the order-$s$ subgroup,
the polynomial for the character sum, up to a nonzero scalar, is
$$
 \prod_\omega\prod_{(a,c)\in\mathcal U}
          \big(1+2^c(A_\omega Z)^a\big).
$$
We only need one simple root over the algebraic closure. If two factors
$(\omega,a,c),(\omega',a',c')$ share a root, raise their binomial
equations to $a'$ and $a$ respectively and divide. This gives
$$
 (A_\omega/A_{\omega'})^{aa'}=(-1)^{a'-a}2^{ac'-a'c}.
$$
Raising to $2\prod r_i$ shows $s\mid ac'-a'c$.
But $2R_*^2<s$, so $c/a=c'/a'$. The equation then forces
$\omega=\omega'$ since the ratio has odd order and every $r_i$
is coprime to $aa'$. Within one copy and one equal-ratio class, write
$(a,c)=b(a_*,c_*)$ with $(a_*,c_*)$ primitive and $a_*>0$.
Choose $b$ largest in that class and set $2^{c_*}(A_\omega Z)^{a_*}$
equal to a primitive $2b$-th root. No smaller positive power gives
$-1$. The root is nonzero and simple since $a<p$. It stays simple
under $Z\mapsto Z^{(p-1)/s}$, which is separable away from zero.

The second numerator $2^k+1$ in (3) can now be replaced by
$2^k tL R_*+1$. The character sum bound for a polynomial with a root
of odd multiplicity follows by removing square factors and accounting
for their roots. In particular the last-variable term is
$\le P^{-0.03+o(1)}$, leaving (4) unchanged. This uses the exponent
$1/100$ in the slope cutoff. The condition $2R_*^2<s$ alone would not
give the required Weil saving.

Use §5 with $\epsilon=\epsilon_*/2$ and retained density $\rho/2$.
The slack still holds because $\log(1/(b-a))=O(k)$ and $b\ge1/2$.
A fraction $\gg\epsilon_*\rho$ of grids works for each exceptional $x$.
The fraction of successful labels on each such grid is at most
$\exp(-c\epsilon_*^3\rho t^{k+1})$ for an absolute $c>0$.
Since $\epsilon_*^3\rho t^k>B 2^{44k}$ and
$\epsilon_*\rho/(dt)>1/\sqrt U$ eventually, the budgets, hit threshold
and interpolation of §6 still work. Only the size bound $x\le2X$
is needed there. Test (9) directly on the recovered integers using
the whole bank. The union over the specified choices costs
$\exp(O(tL))=T(X)$.

### Application at the same degree

For odd $n$ in the block and $v\mid n$ write
$$
 V_{n,v}=\prod_{\substack{b\mid v\\b>1}}\operatorname{Res}(\Phi_b,A_n),
 \qquad A_n=\operatorname{lcm}(1,\ldots,n) F_n .
$$
All these integers use **the same** $A_n$. Products over the empty set
are 1. At a common prime $p$, the geometric polynomial
$G_v=(Z^v-1)/(Z-1)$ is monic of even degree with constant term 1.
Taking its resultant with the reduced $A_n$ gives
$$
 \chi_p(V_{n,v})=\chi_p(3(1+2^v)),
$$
including zeros, by $G_v(-2)=(1+2^v)/3$ and Frobenius.
This uses a polynomial identity even when $p\mid v$.
Put $H=\lfloor L/1000\rfloor$ and $D_*=\operatorname{lcm}(1,\ldots,H)$.
By the prime number theorem $D_*\le R_*$ for large $X$.

Choose as sign vectors all products of the signs for odd indices
$1\le v\le H$. These signs are determined by $v$ and $p$ alone and
are nonzero since $2^H+1<P$. Use as catalogues, for every $D\mid D_*$,
the forms $(D/b)Y$ with $b\mid D$ and $b\le H$, and use all nonempty
subsets. There are at most $D_* 2^H$ choices. For any $n$ take
$D=\gcd(n,D_*)$, $x=n/D$. Each exceptional $x$ accounts for at most
$D_*$ degrees. Hence, outside $T(X)$ odd degrees in the block:

1. All $V_{n,n/b}$ with $b\mid n$, $b\le H$, including $W_n$ at $b=1$,
   are independent modulo squares **after quotienting by the classes
   generated by all individual conductors of indices $1<v\le H$ dividing
   $n$**. Indeed those individual products and the corresponding $V_{n,v}$
   generate the same space by triangular inversion on divisors.
   Each nonempty product of the large-index columns, multiplied by any
   such small-index product, has mean sign of absolute value
   $<\epsilon_*$ by (9).
2. On any $j\le k$ distinct large-index columns one can multiply each
   column individually by any of those small-index products. Every
   prescribed word in $\{-1,1\}^j$ then occurs at a proportion
   $2^{-j}+O(2^{-3k})$ of the bank. In particular this holds
   simultaneously over the choices. Expand the word indicator by
   $\prod(1+\sigma_i f_i)/2^j$ on nonzero entries. All nonempty
   correlations are covered by (9). The error from zeros is
   $o(2^{-10k})$. Indeed each zero requires $s\mid v$, so the
   number of possible last coordinates for one index is $O(U)$,
   and the fraction of cells lost is at most $O(j U/(\rho\,|\text{last side}|))$.
   This also proves the independence assertion for arbitrary product
   lengths up to $H$, using $H$ in place of $j$ in the zero bound:
   a square could have only signs 1 and 0 with mean $1-o(1)$.
3. Under (7), each of the nonempty products in item 1 has an odd
   valuation at a prime $>\eta'\sqrt n$ for an absolute $\eta'>0$
   sufficiently small. Each conductor is a square unit on the first
   band, since there the reduced polynomial is a monomial and
   $\Phi_b$ has even degree and constant term 1 for odd $b>1$.
   Apply the proof of (8) to the signed squarefree representative of
   the product itself against 1. Thus the independence in item 1
   survives deletion of **all** valuation rows at or below that cutoff.

These statements include odd squares, with at most $T(X)$ exceptional
roots on passing to the appropriate blocks. The same argument for (9)
also allows indices of the form $v=ax+c$ dividing a common $n$, with
the exceptional set on $x$. For these general forms the statement is
uniform over $n$ in the block for a good $x$. It does not give a count
of exceptional $n$ without a bound on the multiplicity of the parameter.
For a specified prime root $q$ with $n=q^2$, the automatic cofactor
family above contains only $W_n$ for large $q$. In particular it does
not decide whether the two conductors of a surviving $q$ can cancel.
The [mixed grid argument](mixed-grid-layers.md) treats the two
layers simultaneously for all but $Q^{1/2+o(1)}$ roots in a block at
scale $Q$. It still allows every residual root among those exceptions.

### Finite mixed-index controls

Run `python3 Yamamura/Research/check_affine_packets.py` with Python
3.12.16. For $m=x(x+2)$ and $n=m^2$ we use the eight indices
$a x,a(x+2)$ for $a=1,3,5,7$ together with $3,5,n/3,n$.
The script checks divisibility, the third quarter and every prime with
$2p^2\le n<3p^2$. It counts all joint sign words and checks one
representative per word by an independent geometric-sum recurrence and
quadratic reciprocity. For the last column alone a negative sign
detects the degree.

| $x$ | $m$ | Prime search interval (inclusive) | Nonzero rows | Rows with a zero | Distinct words | Min–max occurrences | Only last sign negative at |
| ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 2,275 | 5,180,175 | 2,990,776–3,662,936 | 44,712 | 12 | 4,096 | 2–24 | 3,020,123 |
| 3,255 | 10,601,535 | 6,120,800–7,496,417 | 87,439 | 0 | 4,096 | 7–38 | 6,140,999 |

Both are actual composite roots outside `Residual`. The finite statement
uses two additional top indices with nonlinear dependence on $x$.
It is a direct check, independent of the asymptotic affine claim.
