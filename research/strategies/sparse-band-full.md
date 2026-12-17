# Signed bias over the entire moving second band

Supplement to [sparse-band-decoding](sparse-band-decoding.md), node
`sparse-band-decoding`, #870 and #871. This is a paper argument using
the same external splitting input as Sections 2–3 there. We show how
to use *all* primes in a dyadic range that qualify for each input.
No extra Lean result is claimed.

## Statement

Keep $B,d$ from the main note. In this supplement use the larger
$P=B^{2^{300d}}$, $H=\operatorname{bits}(P)$ and $L=\log P$.
Thus $L=2^{d^2+O(d)}$, as before. For $X\le n\le 11X/10$ put
$$
 \mathcal A_n=\{P<p\le2P:\ p\text{ prime},\
         2p^e\le n<3p^e\text{ for some integer }e\ge1\}.
$$
For **any** prescribed $\sigma_p\in\{-1,1\}$ on this dyadic range the
number of integers in that block with
$$
 \left|\sum_{p\in\mathcal A_n}\sigma_p
             \left(\frac{3(2^n+1)}p\right)\right|
 \ge \frac{|\mathcal A_n|}{\lceil\sqrt d\rceil}                            \tag{A}
$$
and the deterministic bit complexity of listing them exactly are at most
$$
 \exp\left((\log\log X)\exp(O(\sqrt{\log\log\log X}))\right).
$$
In particular, outside that many exceptions each unweighted sign occurs
on $(1/2+o(1))|\mathcal A_n|$ primes. Zeros are included in the test
and in its denominator. The same conclusion holds for a single common
set consisting of all the primes that work on the whole block.

Use the union of real intervals
$$
 \mathcal I^+=\bigcup_{e\ge1}
    ((X/3)^{1/e},(11X/20)^{1/e}]\cap(P,2P].
$$
It contains every prime in any $\mathcal A_n$. Its length $W$ is
$\asymp P/L$, its intervals are disjoint for large $X$, and there
are $O(\log X/L^2)$ intervals, counting clipped ends.
Indeed the calculation of Section 3 applies with a different constant
inside the numerator logs, and at most two end fragments. The inner
intervals of Section 3 work for **every** $n$. By (3) there, with
$v=1$, the number $N$ of primes in $\mathcal I^+$ and each
$|\mathcal A_n|$ are $\asymp P/L^2$. The active set changes only at
integer endpoints $2p^e,3p^e$, giving $P^{O(1)}$ consecutive cells.
On each cell pad the sign pattern by zeros at inactive primes. It is
enough to list candidates for each of these fixed patterns, filtering
by the cell and (A) at the end.

## 1. Most of the orders can be used

Set
$$
 \tau=2^{-8d},\quad z=P^\tau,\quad \gamma=2^{-7d},\quad
 \theta=1/(10^5d),\quad Y=P^\theta .
$$
For an integer $v$ let $v_{\le y}$ retain exactly its prime powers
supported on primes at most $y$. For all but $O(N/d)$ primes of
$\mathcal I^+$ the following hold, with $h=(p-1)_{\le z}$,
$w=(p-1)_{\le Y}$ and $a=(p-1)/h$:

1. $h\le P^\gamma$, $w\le P^{1/100}$, and $a$ is squarefree.
2. There are between $d$ and $6d$ prime divisors in $(z,Y]$, all
   dividing $\operatorname{ord}_p(2)$.
3. $D=\gcd(a,\operatorname{ord}_p(2))>P^{1/2+\gamma}$.

Here all estimates can first be made in the probability space with
weights $\log p$, equivalent up to absolute factors to counting.
By (3) of the main note, uniformly for $v\le P^{1/100}$,
$$
 \Pr(v\mid p-1)=1/\varphi(v)+O(P^{-0.009}).
$$
We used $\log X=P^{o(1)}$ and divided the sum of the interval errors by
$\asymp P/L$. For $y=z,Y$ it follows that
$\mathbb E\log((p-1)_{\le y})\ll\log y$: sum $\log q$ over
$q^j\mid p-1$ with $q\le y$, $q^j\le P^{1/200}$. The main term is
$O(\log y)$ by Mertens, and there are $O(yL)$ errors. For larger
powers, retain the first crossing of $P^{1/200}$ at each prime.
It is below $P^{1/100}$ and contributes probability
$O(P^{-1/200})$ for each $q$, with log cost at most $2L$ on a hit.
Markov gives both size bounds with exceptions $O(N/d)$.
Primes with $q^2\mid p-1$ for some $q>z$ cost $O(P/z)$ by size.

The count of divisors that are primes in $(z,Y]$ has mean
$\mu=\log(\theta/\tau)+O(1)=8(\log 2)d-\log d+O(1)$ and
variance $O(d)$ by the same estimate for pairs of distinct primes,
since $Y^2 P^{-0.009}=o(1)$. Both cutoffs $d$ and $6d$ are a
distance $\gg d$ from $\mu$. Chebyshev gives the stated exceptional
bound. For a missing factor of the order apply (4) of the main note.
That proof works uniformly for $z<q\le Y$ because
$\log\Delta/[K:\mathbb Q]\ll L$ and the only ramified primes are
$2,q$. Summing gives $O(P/(zL)+Y P^{0.99})=o(N/d)$.

### Excluding divisors near the square root inside the bands

For context the near-square-root divisor issue in multiplicative
orders is classical, see [Kurlberg–Pomerance](https://arxiv.org/abs/math/0405120).
An exceptional set of size $o(\pi(2P))$ need not be small relative to
$N$. The following argument keeps the factor $W/P$ of the moving
intervals throughout.

Assume properties 1 and 2. Primes where the order is below
$P^{1/2-\gamma}$ cost $O(P^{1-2\gamma})=o(N/d)$ by counting prime
divisors of $\prod_{i\le P^{1/2-\gamma}}(2^i-1)$. Otherwise a failure
of property 3 puts the order itself in
$[P^{1/2-\gamma},P^{1/2+2\gamma}]$, since the omitted part divides $h$.
We bound the number of primes with *any* divisor of $p-1$ there.

For fixed $w$ the part $w/h$ has at most $2^{6d}$ possible divisors
$b$. A divisor in the interval has form $b b_0 u$ with $b_0\mid h$
and $u$ free of primes $\le Y$. Thus it suffices to count
$$
 P^{1/2-2\gamma}\le bu\le P^{1/2+2\gamma},\qquad
 p=1+wuv\in\mathcal I^+,\qquad u,v\text{ free of primes }\le Y .
$$
This is where the uncounted choices of $b_0$ are absorbed into the
interval width. In particular $u>P^{0.48}$ and $wu<P^{0.52}$ eventually.

For fixed $w,b$ the reciprocal sum over $u$ is
$O(\gamma/\theta)$: there are $O(1+\gamma L)$ dyadic intervals
and the one-class sieve at $Y$ costs $O(1/(\theta L))$ in each.
For fixed $w,u$, the two-class upper sieve at $Y$ on $v,1+wuv$
gives $O(W/(\varphi(wu)\theta^2 L^2))$ possibilities.
All the unclipped lengths are $\gg PL/(wu\log X)>Y^{5000}$
eventually, and clipped fragments may be enlarged to whole intervals
at cost $O(W)$ before rescaling. The ratio $u/\varphi(u)$ is bounded
since $u$ has $O(1/\theta)$ prime factors above $Y$.
These are precisely the elementary sieves proved in Section 3 of
the main note with the cutoff changed. Finally
$\sum_{w\le P^{1/100}}1/\varphi(w)\ll L$, by expanding
$w/\varphi(w)=\sum_{b\mid w}\mu^2(b)/\varphi(b)$ and using the
convergent series $\sum_b\mu^2(b)/(b\varphi(b))$ (here $\mu$ is
the Möbius function). Summing the bounds gives
$$
 O\left(\frac{W}{L}\frac{2^{6d}\gamma}{\theta^3}\right)=o(N/d).
$$
This proves property 3 with the required coverage.

## 2. Partition by the small part and the marked factors

For each surviving prime choose the first $d-1$ prime factors
$r_1<\cdots<r_{d-1}$ in $(z,Y]$ and write
$$
 p-1=h r_1\cdots r_{d-1}s .
$$
Here $s>P^{0.98}$ for large $X$. Classify edges by $h$, the ordered
dyadic bins $[R_i,2R_i)$ for these primes and $[S,2S)$ for $s$.
Inside a box take as vertices **all** primes of each corresponding
bin, and all integers without prime factors $\le z$ in the last bin.
Keep as edges just the selected tuples. Ties of bins are allowed.
The representation is unique, including when $s$ contains more marked
range primes. A sample will still require pairwise coprimality of its
vertices. Write $M_i$ for the vertex counts. Uniformly,
$$
 R_i/L\ll M_i\ll R_i/(\tau L),\qquad M_d\asymp S/(\tau L).
$$
The assertion about $M_i$ is for $i<d$. These follow from the prime
number theorem and the elementary sieve in the main note.

We need two uniform sparsity estimates.

**Total volume.** The sum of $\prod_i M_i$ over nonempty boxes is at
most $2^{50d}P$ eventually. For each $h$ and ordered sequence of prime
bins, $\sum S\le4P/(h\prod_{i<d} R_i)$ by a geometric sum. For dyadic
lower endpoints $R$ meeting $(z,Y]$ put
$w_R=\#\{R\le q<2R:q\text{ prime}\}/R$.
Then $\max w_R=o(1)$ and
$$
 \sum_R w_R\le 2\sum_{z/2\le q\le2Y,\ q\ {\rm prime}}1/q\le12d
$$
eventually. The sum of $\prod_{i<d}w_{R_i}$ over nondecreasing sequences
is at most $\prod_R(1-w_R)^{-1}\le\exp(24d)$. Indeed the expansion
allows every multiplicity of every bin, and the ordering fixes a
unique sequence for each such choice. Summing $1/h$ costs at most
$2L$. Together the bound is $O(P\,2^{8d}\exp(24d))$ as asserted.
Discard boxes of density $\rho<2^{-60d}/L^2$. This discards $o(N/d)$
edges.

**Line bound.** With all other vertices fixed the fraction of choices
that form an edge is at most $2^{18d}/L^2$. Write $p=1+c v$, varying
the last free vertex $v$ in a bin $[V,2V)$. If an edge exists then
$cV\asymp P$. Enlarge the clipped band intervals as above. After
rescaling, lengths are $\gg VL/\log X$ and total length $O(V/L)$.
Use the two-class upper sieve at $z^{1/10000}$ on $v,1+c v$.
All candidate vertices on edges have no prime factor $\le z$.
Since $V\ge z/2$ and $\log X=P^{o(\tau)}$, the interval lengths exceed
$z^{1/2}$. The loss $c/\varphi(c)\ll\log L$ follows by Mertens up to
$L$ and the bound $O(L/\log L)$ on the number of larger factors.
Dividing by $\gg V/L$ choices gives
$O((\log L)2^{16d}/L^2)$ as required.

A zero of $2^n+1$ at a retained prime implies $r_1\mid n$. Counting
multiples of each such prime among all $p-1$ costs at most
$O(P\log X/z)=o(N/d)$, uniformly in the original integer. This
establishes the claimed control of zeros even after reinstating the
discarded primes.

## 3. Decoding with the growing parameters

For any input in (A) the signed sum, up to a global sign, is
$\gg N/\sqrt d$ and the loss in discarding primes is $O(N/d)$.
Consequently some retained box has signed sum at least $1/d$ times
its number of edges. The algorithm examines every retained box,
both global signs and every class modulo $h$, instead of the parity
step in the main note. There are $P^{O(1)}$ such choices, including
the cell. In the order calculation of Section 5 the fixed class
modulo $h$ contributes the constant $a$ there. All varying moduli
are coprime at an edge. The respective orders are $r_i$ and
$D/\prod r_i>P^{0.48}$, so the full joint order is $D$.

Here are the replacement parameters for Sections 4–6 of the main note:
$$
 \begin{aligned}
 k&=\left\lfloor H^{3/(d-1)}/2^{50}\right\rfloor,&
 \Delta_*&=\lfloor H/2^{20d}\rfloor,&
 T&=kH/2^{120d},\\
 t&=1/(8d),&
 m_*&=dk\,2^{8d+2},&
 \beta&=2^{-150d}.
 \end{aligned}
$$
Only the following estimates change.

* Reject samples with a repeated prime factor anywhere in their product.
  There is **no** rejection rule for further primes of $(z,Y]$ in
  the last part. Conditional on a valid edge the probability of
  rejection is $o(1/d)$: the fresh last vertices cost $O(L/z)$ each
  for squares, any already fixed label has $O(1/\tau)$ prime factors,
  and a specified factor $\ge z/2$ hits a fresh vertex with probability
  $O(L/z)$. Sum over $O((dk)^2)$ pairs. This uses
  $k=2^{3d+O(1)}$.
* Trimming loses conditional probability at most
  $d(1+k^{d-1}2^{18d}/L^2)/\Delta_*=o(1/d)$.
  Also $T=o(\rho k^d/d)$, since
  $k^{d-1}\sim H^3 2^{-50(d-1)}$ and $\rho\ge 2^{-60d}/L^2$.
  Thus a proportion at least $\rho/(4d)$ of all samples succeeds
  for any input of bias at least $1/d$ in this box.
* Formula (7) now gives $\eta\le\exp(-L2^{-10d})$ since
  $1/z=\exp(-L2^{-8d})$ and $\sqrt p/D\ll P^{-\gamma}$.
  This is at most $t\exp(-2td\Delta_*)$. Hence (8) holds, since
  $2t^2 T/L\gg k2^{-120d}/d^2$ and
  $\beta m_*=O(dk\,2^{-142d})$. Each last vertex has at most
  $2/\tau$ prime factors. The marked prime vertices count once each.
* With the bin bounds above the largest sample product divided by
  the number $M$ of samples is at most $\exp(O(dk\log L))$.
  Hence (10) still holds. The right side of (11) is
  $o(\rho M/d)$, since $m_*=2^{O(d)}$ whereas
  $\beta L=2^{d^2+O(d)}$. Finally $\log B=L2^{-300d}=o(\beta L)$,
  so the interpolation estimate still applies. The preceding
  fixed class modulo $h$ imposes no condition on the interpolation
  lattice. It is checked on the output.

Use the exact guards in Section 6 with local threshold $1/d$.
As an additional guard, for each cell require that the number of
discarded primes plus $N/d$ is smaller than
$|\mathcal A_n|/\lceil\sqrt d\rceil$, and enumerate the cell directly
on failure. This guard passes eventually by Section 1. Filter the
union of the candidate lists by the exact original test (A).
The total cost remains $P^{O(dk)}$, giving the claimed bound.
In particular allowing the entire moving set does not supply a
pointwise proof for a root that survives it.

## 4. An exact finite check of the moving endpoints

For a finite control use **all** second-band tests $5\le p\le60\,000$
throughout $6\cdot 2^{7777}\le m^2<7\cdot 2^{7777}$, restricted to
$m=1+Mj$ with $j$ a positive integer and $M=\operatorname{lcm}(1,\ldots,500)$.
This checks a different numerical regime from the asymptotic proof.
Every test prime $\le500$ gives $3(1+2^{m^2})=9\bmod p$.
Among this progression let $F(t)$ be the fraction of roots admitting
at most $t$ negative tests, including roots with no negatives.
The following strict inequalities are from integer arithmetic.

| $t$ | Lower bound on $F(t)$ | Upper bound on $F(t)$ |
|---:|---:|---:|
| 0 | $2^{-100}$ | $2^{-99}$ |
| 9 | $2^{-59}$ | $2^{-58}$ |
| 19 | $2^{-33}$ | $2^{-32}$ |
| 29 | $2^{-17}$ | $2^{-16}$ |

For each $p>500$ split the interval at the first $j$ reaching $2p^e$
and $3p^e$, where $e$ is the largest exponent with $2p^e<7\cdot2^{7777}$.
No other exponent can contribute, by the ratio of the endpoints.
There are 344 distinct contributing primes above 500, 197 cells,
and 235 to 261 such primes active per cell. The sign as a function
of $j$ has period dividing
$$
 b_p=(p-1)/\gcd(p-1,M).
$$
Two distinct prime powers dividing $p-1$ and exceeding 500 would
have product greater than $60\,000$ if their bases differed. Thus
$b_p$ is one or a prime power. Group the periods greater than one by
prime base and count the number of negatives on each residue modulo
the largest power in that group. Period one never gives a negative
sign. The polynomial with coefficient at $i$ equal to the number
of residues giving $i$ negatives multiplies across groups by CRT,
without any independence assumption on primes in the same group.

For a cell of length $aT+r$ with $0\le r<T$, where $T$ is the lcm
of the active periods, let $C$ be the resulting count up to $t$ over
a full period. The cell contributes between
$aC+\max(0,r-(T-C))$ and $aC+\min(r,C)$ hits. The period bit lengths
are between 1052 and 1155, and every cell has at least $2^{1998}$
full periods. Summing the bounds over the cells gives the table.
For $t=0$ even the lower count has bit length 3063. These roots
**only** escape the indicated finite tests. Every root in the
complement has a witness to the actual nonsquare discriminant and
symmetric group via `Detects.nonsquare` and `galois_iff`.

Run [check_moving_period_mass.py](../../Yamamura/Research/check_moving_period_mass.py)
with Python 3.12.16 and SymPy 1.14.0:

~~~sh
python3 Yamamura/Research/check_moving_period_mass.py
~~~

All 648,048 entries of the individual sign tables are checked twice,
using reduced exponents with Euler's criterion and the recurrence
for $2^{(1+Mj)^2}$ with membership in the set of squares. The ratio
of consecutive values starts at $2^{M^2+2M}$ and is multiplied at
each step by $2^{2M^2}$. This is a finite computation outside Lean.
