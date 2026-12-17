# Decoding signed second-band biases with a growing number of factors

Paper candidate for [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870)
and [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
The [Lean file](../../Yamamura/Research/SparseBandTail.lean) treats the
finite exponential moment and tail **given** a local correlation bound.
The analytic estimates, its application to characters and the algorithm
below are mathematical arguments, outside the checked result.

The [full-band supplement](sparse-band-full.md) proves a paper
extension to every eligible prime in a dyadic range that varies with
the input, at a larger scale $P$. It also gives finite counts throughout
a third-quarter progression with the moving endpoints included.

## 1. Claim

For all sufficiently large integers $X$ there is a deterministic set
$\mathcal B$ of distinct primes in $(P,2P]$, common to every integer
$n\in[X,11X/10]$ in the sense that
$2p^e\le n<3p^e$ for some $e=e(p)\ge1$. We take
$P=\exp((\log\log X)^{1+o(1)})$ as specified below.
The set has size $P^{1-o(1)}$. For any fixed rational $0<\epsilon\le1$
and **any** prescribed signs $\sigma_p\in\{-1,1\}$, the number of
integers in this interval satisfying
$$
 \left|\sum_{p\in\mathcal B}\sigma_p
       \left(\frac{3(2^n+1)}p\right)\right|
       \ \ge\ \epsilon|\mathcal B|                                      \tag{1}
$$
and the deterministic bit cost of constructing the set and listing
**exactly** these integers are both at most
$$
 \exp\!\left((\log\log X)
        \exp(O_\epsilon(\sqrt{\log\log\log X}))\right).                   \tag{2}
$$
This is $(\log X)^{(\log\log X)^{o(1)}}$. In particular the exponent
of $\log\log X$ *inside* the outer exponential tends to one.
There is no assertion of a fixed power of $\log X$, a practical
threshold, or an empty list.

For all but (2) integers in the block each sign occurs on at least
$(1/2-\epsilon)|\mathcal B|$ of the unweighted tests. Indeed zeros
are uniformly negligible by §3. With positive prescribed signs and
$\epsilon=1/2$ in (1), this gives the same bound (2) on the number
of **residual odd roots up to $X$**, prime and composite together.
Use the blocks up to $X^2$, advancing from $Y$ to $\lfloor 11Y/10\rfloor+1$.
The $O(\log X)$ blocks fit in (2). Filter by odd squares, the dyadic
condition, the prefix cutoff and the absence of a negative sign in the
chosen set. For small blocks one may enumerate directly whenever
$2B\prod_{i=2}^d M_i>|\mathcal B|$ (with $B$ from §2), or the set
is empty. Otherwise at most half the scores can be zero by the last
paragraph of §3, so an input with no negative scores satisfies (1).
This lists a **superset** of the residual roots within the
same cost. An individual survivor can have a witness outside the set.
The cost to find a prescribed signed bias is independent of which
integers will be on the list. Section 7 also treats twists by small
integers and large odd valuations.

The implication for the fixed polynomial is
[`Detects.nonsquare`](../../Yamamura/Research/OddSquareCriterion.lean).
For every omitted odd square $n=m^2$ with $m\ge3$, the odd-square
reduction and the band tests prove that the discriminant is nonsquare
and the group is symmetric. Even for any prescribed rational
squareclass the number of odd square degrees in it satisfies (2).
To see this, write $W_n$ for the full integral conductor product.
At odd squares $[W_n]=[\operatorname{disc} F_n]$ by the
[conductor identity](../../Yamamura/Research/TruncatedLogConductorProduct.lean).
If $W_n=bv^2$ with $b$ the same signed squarefree integer, then $v$
is integral. Reduction at $p$ gives
$3(2^n+1)=b w^2\bmod p$ by the two-term resultant
([#945, residue](https://github.com/porarrirr/yamamura-conjecture/blob/e8db6763b0f1adc659a99559a061c175aec15cbc/Yamamura/Research/SignedBandProduct.lean)).
Take $\sigma_p=(b/p)$ when nonzero, and 1 otherwise.
Every nonzero summand in (1) is then positive. This counting claim is
uniform in $b$. Processing an externally supplied $b$ also costs time
depending on its bit length.

### Relation to earlier arguments

The two-coordinate algorithms of
[#927](https://github.com/porarrirr/yamamura-conjecture/blob/dc922d2ccb73d04f82a785f30f0129308f90729d/research/strategies/adaptive-band2-recovery.md)
and [#945, §5a](https://github.com/porarrirr/yamamura-conjecture/blob/e8db6763b0f1adc659a99559a061c175aec15cbc/research/strategies/signed-band-concentration.md)
have cost $\exp(O((\log\log X)^2))$. We use the splitting input
from #927 and the prefix reduction from #945. Our set of primes is
different, grows faster than any fixed power of $\log X$, and is
sparser relative to its own scale. The simultaneous many-factor
investigation in #870 also considers grids. Here the selection is
sparse, the number of parts grows, the signs are arbitrary, and a
fixed positive bias suffices. Trimming a sample **before** the moment
estimate keeps the cost of its neighbouring edges under control.
Only $2^{O(\sqrt{\log\log\log X})}$ coordinates of a putative integer
need to be described at once.

## 2. Parameters and a splitting estimate

Write $\operatorname{bits}(x)=1+\lfloor\log_2 x\rfloor$ on positive
integers. Set
$$
 B=\operatorname{bits}(X),\quad
 d=\max(3,\lfloor\sqrt{\operatorname{bits}(\operatorname{bits}(B))}\rfloor),
 \quad P=B^{2^{20d}},\quad H=\operatorname{bits}(P),\quad L=\log P .
$$
Then $L\asymp H=2^{d^2+O(d)}$, $d\to\infty$ and $\log X=P^{2^{-20d}+o(2^{-20d})}$.
All constants below are absolute unless indicated. In particular
$2^{O(d)}=L^{o(1)}$. Use real endpoints with exact integer power
comparisons, and put
$$
 R=P^{1/(1000d)},\qquad z=P^{1/(10^7 d)},\qquad \delta=d^{-4}.
$$

We use as an external theorem the zero-free half-plane
$\Re s>31/32$ of [Cureton–Thorner, Thm. 1.1](https://hexagonmath.org/2610.00200v2)
for Dedekind zeta functions. This input is stronger in scope than a
statement just for Dirichlet characters. It is not added to Lean.
Here are the uniform estimates we need, including the shrinking intervals.

For $P\le a<b\le2P$, $v\le P^{1/100}$,
$$
 \sum_{\substack{a<p\le b\\p\equiv1\bmod v}}\log p
 =\frac{b-a}{\varphi(v)}+O(P^{0.99}).                                    \tag{3}
$$
For each prime $R\le r\le2R$,
$$
 \#\{P<p\le2P:r\mid p-1,\ 2^{(p-1)/r}=1\bmod p\}
 \ll P/(r(r-1)L)+P^{0.99}.                                               \tag{4}
$$
For completeness use the smoothed explicit formula as in
[the Artin manuscript, §9](https://github.com/openai/math/blob/main/preprints/Primitive-roots-for-every-admissible-integer-base-October-4-2026/primitive-roots-all-integer-bases.pdf)
or the integrated prime-ideal formula in
[Grenié–Molteni](https://arxiv.org/abs/1312.4465). We detail why
the zero-free input suffices. For a Galois number field of degree $g$ and
absolute discriminant $\Delta$ the integrated von Mangoldt sum
$$
 \sum_{N\mathfrak a\le x}\Lambda_K(\mathfrak a)(x-N\mathfrak a)
 =x^2/2+O\big(x^{1+31/32}(\log\Delta+g)\big),\qquad x\ge 2.
$$
Indeed the Mellin kernel is $x^{s+1}/(s(s+1))$.
One may shift only to $\Re s=1/64$ so that no pole at zero
is crossed. The unit-height zero count is
$O(\log\Delta+g\log(3+|t|))$, by the real part of the completed
logarithmic derivative at $2+it$ and positivity of the zero terms.
Symmetry puts every nontrivial zero in $1/32\le\Re s\le31/32$.
The sum over zeros is absolutely bounded as claimed. Subtracting
the completed logarithmic derivatives at $2+it$ and $1/64+it$
gives the same unit-height bound on the latter line, since distant
zeros have weight $O((1+|t-\Im\rho|)^{-2})$ and nearby zeros are a
fixed horizontal distance away. The gamma terms follow from Stirling
and the Euler product at 2 costs $O(g)$. For the horizontal segments
take heights in successive unit intervals at distance
$\gg 1/(\log\Delta+g\log(3+|t|))$ from the zero ordinates, giving
at worst the square of the unit-height bound there. This suffices
with the quadratic kernel. No GRH error term is used.

Forward and backward differences of step $P^{63/64}$ sandwich the
ordinary ideal sum by monotonicity. For $P\le x\le2P$ this gives error
$O(P^{63/64}(\log\Delta+g))$. In differences over $(a,b]$ the
higher powers and higher residue degrees cost $O(g\sqrt P\,L^2)$.
For both fields used below all ramified primes are smaller than $P$.
Each unramified rational prime of residue degree one contributes
$g\log p$. Divide by $g$. For $\mathbb Q(\zeta_v)$ one has
$\log\Delta/g\le\log v$ and splitting means $p\equiv1\bmod v$.
For $\mathbb Q(\zeta_r,2^{1/r})$, Eisenstein at a prime over 2 gives
$g=r(r-1)$, and the relative polynomial discriminant bounds
$\log\Delta/g\ll\log(2r)$. Splitting is exactly the condition in (4).
This proves (3) and (4) with room in the exponent.

## 3. A sparse set with uniform bounds on every line

Write $A=\log(X/2)$. Use all positive integers $e$ with
$5P/4\le\exp(A/e)\le7P/4$ and take the union $\mathcal I$ of
$$
 \big(\exp((A-\log(5/4))/e),\exp(A/e)\big].
$$
The intervals are disjoint for large $X$, since
$A>(e+1)\log(5/4)$. They lie in $(P,2P]$, have lengths
$\asymp PL/A$, and number $\asymp A/L^2$, by taking reciprocals of
the logarithmic endpoints. Their total length is $W\asymp P/L$.
For primes $p$ therein, $2p^e\le X$ and $3p^e>6X/5$.

Split $(R,(1+1/d)R]$ into $d-1$ equal left-open pieces $J_i$.
For $i<d$ take the vertex set $V_i$ of primes $r_i\in J_i$.
Put $U_0=R^{d-1}$, $S=P/U_0$ and let $V_d$ consist of the integers
$s\in[S/10,2S]$ **rough** in the sense of having no prime factor
$\le z$. Write $U=\prod_{i<d}r_i$, so $U_0<U<3U_0$.
An edge is a tuple of these vertices with
$$
 p=1+2Us\in\mathcal I\text{ prime},\quad
 s\text{ squarefree and free of all primes in }\bigcup_{i<d}J_i,\quad
 U\mid D,\quad D>P^{1/2+\delta},\quad
 D=\gcd(Us,\operatorname{ord}_p(2)).
$$
The map to $p$ is injective since $p-1$ recovers each $r_i$ and $s$.
Take these primes for $\mathcal B$. Put $M_i=|V_i|$.
We will use
$$
 M_i\asymp R/(d L)\ (i<d),\qquad M_d\asymp d S/L,\qquad
 \rho=\frac{|\mathcal B|}{\prod_i M_i}\gg L^{-2}.                        \tag{5}
$$
Moreover with **any** $d-1$ coordinates fixed the proportion of
choices of the last free vertex giving an edge is $\ll d/L^2$.
These bounds are uniform in the growing $d$. The first size estimate
uses the prime number theorem with classical exponential error in
$\sqrt{\log R}$, since $|J_i|=R/(d(d-1))$.

### Sieve bounds used here

We give details of the level to control constants in the growing
dimension. The sieves themselves only have dimension at most two.
With multiplicative densities $0\le g(q)<1$, $g(q)\le 2/q$ at
primes $q\le z$, the main term for sifting is bounded above and
below by absolute multiples of the unsifted mass times
$\prod(1-g(q))$. Allow an additive error bounded by
$O(1+\log\log z)$ times the sum of absolute remainder terms over
squarefree moduli $v\le z^{1000}$.

Indeed put primes in $(z^{2^{-j-1}},z^{2^{-j}}]$ for $j\ge0$.
Handle the fixed small primes exactly, so by Mertens each remaining
group has $\sum g(q)\le 4$ and $g(q)\le1/2$, whence product at
least $e^{-8}$. In group $j$ use the upper and lower Bonferroni
truncations $U_j,L_j$ of orders $2(j+200)$ and $2(j+200)-1$.
The upper weights are nonnegative. The product of the indicators
lies between $\prod U_j$ and
$\prod U_j-\sum_j(U_j-L_j)\prod_{i\ne j}U_i$ by telescoping.
In the multiplicative model the relative errors sum to at most
$\sum_{j\ge0}e^8 4^{2(j+200)}/(2(j+200))!<1/4$.
Expansion uses level at most the fixed small-prime product times
$z^{\sum_j 2(j+200)2^{-j}}=z^{804}$.
This gives the assertion for all sufficiently large $z$.

In particular on an integer interval of length $Y\ge z^{5000}$,
roughness alone costs a factor $\asymp1/\log z$ and requiring both
$u$ and $1+c u$ rough for even $c$ costs at most
$$
 O\left(\frac{c}{\varphi(c)(\log z)^2}\right).
$$
There are two forbidden classes except at primes dividing $c$,
where there is one. The ratio of the missing factors away from
2 is $\ll c/\varphi(c)$ by the convergent product of
$1+O(q^{-2})$ after dividing by $q/(q-1)$. The remainder per
modulus is at most $2^{\omega(v)}\le v$, with $\omega$ counting
distinct prime factors. These errors are negligible.
This also proves the asserted size of $V_d$.

### Counting the edges

For fixed $(r_i)$, count primes $p\in\mathcal I$ with $p\equiv1\bmod 2U$
and sift $s=(p-1)/(2U)$ for roughness. It already lies in $[S/10,2S]$.
For $v$ in the sieve the modulus $2Uv$ is $\le P^{1/100}$,
and (3) gives a main term $W/\varphi(2Uv)$ for logarithmic weights.
The relative factors are $1/2$ at 2 and $1/(q-1)$ at odd $q\le z$.
Their complementary product is $\asymp1/\log z$. The accumulated
error $\ll (1+\log\log z) z^{1000} A P^{0.99}$ is
$o(P/(U L^3))$, since $U\le 3P^{0.001}$ and $A=P^{o(1)}$.
Thus there are $\gg d S/L^3$ choices before the remaining exclusions.

For each $q\in\bigcup_{i<d}V_i$, count $q\mid s$ by writing $s=qw$.
Vary $w$ over the rescaled band intervals. Sifting $w,1+2Uqw$
costs $\ll d^2/L^2$ by the preceding bound. Their total interval
length is $\ll S/(q L)$ and each length exceeds $z^{5000}$ since
$A=P^{o(1)}$. The ratio $2Uq/\varphi(2Uq)$ is bounded.
The sum of $1/q$ here is $\ll1/L$, so these exclusions cost
$O(d^2 S/L^4)$. Squares of primes above $z$ cost $O(S/z)$ by
summing $2S/j^2$ over integers $j>z$.

Also exclude $s$ having a divisor $v$ with
$P^{1/2-\delta}\le Uv\le P^{1/2+\delta}$.
Such $v$ is rough. On each dyadic interval $[V,2V)$ its count is
$\ll dV/L$, so the sum of its reciprocals is $\ll d(\delta+1/L)$.
Write $s=vw$ and sieve $w,1+2Uvw$ as above. The lengths are now
$\gg P^{1/2-\delta}L/A$, still above $z^{5000}$. The coefficient
has bounded ratio to its totient because all its odd factors are
above $z$ and there are $O(d)$ of them with multiplicity. This removes
$O(d^3(\delta+1/L)S/L^3)=o(d S/L^3)$ choices.

After these deletions the prime determines its tuple. Two global
deletions now suffice.

* If $r_i\nmid D$, the simple factor $r_i\mid p-1$ implies
  $2^{(p-1)/r_i}=1\bmod p$. By (4) over the marked ranges this
  costs $O(P/R+RP^{0.99})$ primes.
* If $D<P^{1/2-\delta}$, then $\operatorname{ord}_p(2)\le2D$ since
  $Us$ is odd. Count prime divisors of
  $\prod_{j\le 2P^{1/2-\delta}}(2^j-1)$ by its logarithm,
  giving $O(P^{1-2\delta})$ primes.

Both are $o((dS/L^3)\prod_{i<d}M_i)$, whose denominator loss relative
to $P$ is only $\exp(O(d\log L))$, while
$\min(\log R,\delta L)\gg L/d^4$. With $U\mid D$ the intermediate
range of $D$ is already excluded by $v=D/U$. This proves (5).

For the line bound vary $s$ alone and apply the two-class upper
sieve with coefficient $2U$ to the rescaled bands of total length
$O(S/L)$. If instead $r_i$ varies, the coefficient is
$c=2s\prod_{j\ne i,\,j<d}r_j$ with $c/\varphi(c)\ll1$.
The interval for $1+c r_i$ has length $O(P/d^2)$.
Within $[P,2P]$ consecutive upper endpoints have spacing
$\asymp PL^2/A$ by differentiation. Thus at most
$O(1+A/(d^2L^2))$ bands meet the interval. Cover even the two
end fragments by whole rescaled bands, each of length $\asymp RL/A$
which exceeds $z^{5000}$ since $2^{-20d}=o(1/d)$.
Total length is $O(R/(d^2L))$. The two-class bound costs $O(d^2/L^2)$
again. Division by the corresponding $M_i$ in (5) proves the line bound.

Finally a zero of $2^n+1$ forces $r_1\mid n$ as $r_1$ is odd and
divides the order. There are $O(\log X)$ such primes per $n$.
Even counting all other vertices gives proportion
$O(L^2\log X/M_1)=o(1)$ of the edges, by (5).

## 4. Sampling and trimming

Take
$$
 k=\left\lfloor H^{3/(d-1)}/2^8\right\rfloor,\quad
 \Delta_*=\lfloor H/2^{4d}\rfloor,\quad T=kH/2^{10d}.
$$
Here $k=2^{3d+O(1)}$ and
$k^{d-1}=(1+o(1))H^3/2^{8(d-1)}$ since $d/k=o(1)$.
Sample $k$ independent uniform vertices with replacement **in each**
part. Count edges by positions, so there are $k^d$ possible edges.
Reject the entire sample if its $dk$ labels (the integer moduli)
are not squarefree and pairwise coprime, or any last-part vertex
contains a prime of $\bigcup_{i<d}V_i$.
Otherwise remove all edges incident to a position of original degree
$>\Delta_*$. Rejected samples contribute zero retained edges.

For **each** potential edge conditioned on **any** valid choice of
its labels, the probability it is lost is $o(1)$ uniformly.
For the rejection step, any further last-part label has probability
$O((S/z)/M_d)=o(1/k)$ of containing a square, and probability
$O((S/L)/M_d)=O(1/d)$ of containing a marked prime by a crude
count. The latter crude estimate is insufficient: for each
$q\in\bigcup_{i<d}V_i$ apply the rough-integer bound to multiples $qw$
with $w$ in the rescaled last-part interval. This gives
$O(dS/(qL))$ choices, hence total probability $O(1/L)$.
Also any two labels can share a prime with probability
$O(d^2L/z)$, even with the first one fixed: it has $O(d)$ factors
above $z$, and each hits a fresh prime vertex with probability at
most $1/M_i$ or a fresh last-part vertex with probability
$O(S/(zM_d))$. Pairs within the original edge are coprime.
The union bound over the $dk$ positions suffices since
$k/L=o(1)$ and $(dk)^2d^2L/z=o(1)$.

For trimming, another edge through one position of the original edge
has a fresh position. Reveal all but this fresh vertex, then use
the line bound in §3. The conditional expected original degree of
each of the $d$ positions is $\le1+O(d k^{d-1}/L^2)$.
Markov and the union bound cost
$O(d/\Delta_*+d^2 k^{d-1}/(L^2\Delta_*))=o(1)$.
All of this conditions only on the chosen edge, **before** rejection.

Fix an input satisfying (1), reversing all signs if necessary, and
write $f_e\in\{-1,0,1\}$ for the signed score at edge $e$.
The expected original score is at least $\epsilon \rho k^d$.
The expected number lost is $o(\rho k^d)$ by the preceding uniform
bound. For the retained set $E$,
$$
 \mathbb E\left[\sum_{e\in E}f_e-(\epsilon/2)|E|\right]
 \ge (\epsilon/2-o(1))\rho k^d .
$$
Samples with $|E|<T$ contribute at most $T=o(\rho k^d)$, using (5).
Since the expression is at most $k^d$, a proportion
$\gg_\epsilon L^{-2}$ of **all** ordered samples have both
$$
 |E|\ge T,\qquad \sum_{e\in E} f_e\ge (\epsilon/2)|E|.                    \tag{6}
$$
This conclusion is pointwise in the input. The set of successful
samples can depend on the input.

## 5. Few residue vectors per retained sample

Fix such a sample of moduli, the global sign, and parity of the input.
Let $\Omega$ be the product of the $dk$ residue spaces, with independent
uniform labels in this section only. Each original integer gives one
vector in $\Omega$ by reduction. By CRT at each edge,
$$
 f_e(x_1,\ldots,x_d)=\sigma_p\chi_p\left(3(1+a\prod_{i=1}^d b_i^{x_i})\right).
$$
The fixed $a$ accounts for parity and $\chi_p$ is the quadratic
character, including zero. The $b_i$ are powers of 2 given by the CRT
idempotents for $2,r_1,\ldots,r_{d-1},s$. Their respective orders
are $r_1,\ldots,r_{d-1},D/U$, pairwise coprime and all $>z$.
The last inequality follows from $D>P^{1/2+\delta}$ and $U<3P^{0.001}$.
The base product is uniform on a subgroup of size $D$.

**Local correlation.** For any product of real functions bounded by
one in absolute value, each missing at least one coordinate of the
edge, the absolute mean of $f_e$ times this product is bounded by
$$
 \eta=\left(\frac{d}{z}+\frac{2^{d+1}\sqrt p}{D}\right)^{1/2^d}
 \ \le\ \exp\left(-\frac{L}{2^{d+1}d^4}\right)                          \tag{7}
$$
for all sufficiently large $X$. For the first inequality, group
each factor under a coordinate it misses. Apply Cauchy–Schwarz in
all variables except coordinate 1, bounding the corresponding group
by one and duplicating coordinate 1 in the remaining average.
Repeat for coordinates $2,\ldots,d$. Products of the earlier copies
still miss their designated coordinate. This bounds the $2^d$-th
power by the mean product over the $2^d$ corners of a random box
with two independent labels per axis.

In this mean the ratios $B_i=b_i^{x_i'-x_i}$ are independent uniform
elements of the respective subgroups, independent of the base product.
A ratio 1 has total probability at most $d/z$. Otherwise all $2^d$
subset products are distinct, by coprimality of orders.
For fixed such ratios, substitute $u^{(p-1)/D}$ for the base product,
with $u$ uniform on $\mathbb F_p^\times$. The polynomial under the
quadratic character is a product of $2^d$ separable binomials with
disjoint roots and has degree $2^d(p-1)/D$. The
[Weil character sum bound](https://people.cs.uchicago.edu/~laci/reu02/paley.pdf)
and removal of $u=0$ give the second term inside (7).
For the last inequality there, $1/(10^7 d)>d^{-4}$ eventually and
$d=O(\sqrt{\log L})$. This step requires a large joint order, even
though the individual marked orders can be small.

**From local correlation to a tail.** Set $t=\epsilon/8$,
$D_*=d\Delta_*$. For one retained edge $i$, let its neighbours be
the other retained edges sharing at least one position with $i$.
There are at most $D_*$. For any subfamily $A$ of these neighbours,
freeze the labels outside $i$ and average over those on $i$.
Each neighbour $j$ misses a position of $i$ because different edges
are different tuples of positions. Thus (7) applies to
$$
 f_i\prod_{j\in A}\exp(t(f_j-1)).
$$
All factors multiplying $f_i$ are in $[0,1]$. By (7) the absolute
average is at most $t\exp(-2tD_*)$, since
$D_*=O(dL\,2^{-4d})=o(L/(2^d d^4))$ for fixed $t>0$.
These are precisely the correlations in `LocalBound.corr`.
For `mix` exchange the coordinates on $i$ between two copies of
$\Omega$. This permutation fixes every score disjoint from $i$.

The following three implications are checked in Lean.

1. For $S'\subseteq E\setminus\{i\}$, put
   $w=\exp(t\sum_{j\in S'} f_j)$. Then
   $\mathbb E(f_i w)\le t\mathbb E w$ (`tilted`).
   Indeed the frozen factors cancel in the comparison, and for each
   neighbour the ratio of the maximum to the minimum factor is at
   most $\exp(2t)$.
2. Since $|f_i|\le1$ and $0\le t\le1$,
   $\exp(t f_i)\le1+t f_i+t^2$. Inserting one edge at a time
   gives $\mathbb E\exp(t\sum_{i\in E} f_i)\le\exp(2t^2|E|)$
   (`moment`).
3. The fraction of vectors with $\sum_{i\in E} f_i\ge4t|E|$ is at most
   $\exp(-2t^2 |E|)$ (`tail`).

In particular the list $\mathcal L$ of residue vectors satisfying the
score in (6), for **any** retained sample of size at least $T$, has
$$
 |\mathcal L|\le|\Omega|\exp(-2t^2 T)
 \le |\Omega| P^{-2\beta m_*},\qquad
 \beta=2^{-12d},\quad m_*=(10^7+2)dk .                                  \tag{8}
$$
Here $m_*$ bounds the total number of prime factors in the sample, since
each last coordinate is at most $2S<P$ eventually and every prime is $>z$. The comparison follows from
$2t^2 T/L\gg_\epsilon k 2^{-10d}$ and
$\beta m_*=O(dk 2^{-12d})$. No equidistribution of the actual
integers among these vectors is asserted.

## 6. Recovering the integers from overlapping samples

We detail the loss in reducing to primes because both the number of
coordinates and the number of factors per last vertex now grow.
Enumerate the $M=(\prod M_i)^k$ ordered samples and construct the lists
by direct enumeration for both signs and both parities. Missing lists
are empty. A sample that is not rejected has a squarefree product of
moduli. Factor it in position order, using increasing prime order within
each vertex. The resulting $m\le m_*$ prime coordinates $q_1,\ldots,q_m$
give a bijection of the residue space with their product by CRT.

For one vector in the list, follow its successive prefixes and let
$N_j$ count list completions at depth $j$. Then
$N_0=|\mathcal L|$, $N_m=1$. By (8) at least one step has
$$
 q_j N_j \ge P^\beta N_{j-1}.                                             \tag{9}
$$
Indeed multiplying the opposite strict inequalities would contradict
(8). At each **fixed** prefix of positive count, at most
$q_j P^{-\beta}$ next labels meet (9), since the child counts sum to
the parent count. For an empty prefix class take the empty list.
Use all possible steps and prefixes in the algorithm.

Fix the sign and parity of the input that give (6). Group the possible
steps by the following data, **without** specifying any residues yet:

* the partition of the ordered prime sequence into the $dk$ positions,
  and the position $j$ in that sequence,
* all the prime values except $q_j$, and the dyadic bin $[Q,2Q)$ of
  $q_j$.

Within one group a choice of $q_j$ determines the full ordered sample.
Earlier primes are fixed, so the input has just one prefix in this
group. The algorithm tries every prefix, with empty lists for absent
or inconsistent choices. Each group and prefix gives a collection of
lists at **distinct primes** $q\in[Q,2Q)$, with size at most
$2QP^{-\beta}$ each.

Here is a useful bound on the number of groups $g$, weighted by their
bin endpoints $Q_g$:
$$
 \sum_g Q_g \le M\exp(O(m_*\log L)).                                      \tag{10}
$$
Indeed the product of the moduli of a sample is at most
$V=((2R)^{d-1}\,2S)^k$, where $V/M\le\exp(O(dk\log L))$ by (5).
For fixed $m$, partition, step, and **all** dyadic prime bins
$[Q_i,2Q_i)$, the number of choices of the other values times $Q_j$
is at most $\prod Q_i\le V$ on nonempty bins. There are at most
$2^m$ partitions, $m$ steps and $(O(L))^m$ bin choices.
This proves (10). A prefix need not be counted in (10): for each
fixed input and group **all** its hits use the same prefix.

Set $h_Q=\lceil Q P^{-\beta/8}\rceil$. By (10),
$$
 \sum_g (h_{Q_g}-1) \le M \exp(O(m_*\log L))P^{-\beta/8}
 =o(M/L^2),                                                             \tag{11}
$$
since $m_*=2^{O(d)}$ and $\beta L=2^{d^2+O(d)}$.
Every input passing (1) hits $\gg_\epsilon M/L^2$ sample lists by (6).
Assign one successful step to each hit. If every group had fewer
than $h_Q$ different primes hit, (11) would fail. Thus the desired
input occurs on at least $h_Q$ prime lists for some group and one
trial of its prefix.

### Interpolation at distinct primes

For clarity we include the last step of
[#945, §5a](https://github.com/porarrirr/yamamura-conjecture/blob/e8db6763b0f1adc659a99559a061c175aec15cbc/research/strategies/signed-band-concentration.md)
with the present thresholds. This is a special case of
[Guruswami–Sahai–Sudan CRT list recovery](https://people.csail.mit.edu/madhu/papers/2000/gss-conf.pdf).
Use $b=\lceil 2QP^{-\beta}\rceil$ and $u=\lceil QP^{-\beta/2}\rceil$.
Here $Q>z/2$ ensures $b\le u$ for large $X$.
Let $A_0$ be the product of the primes for this group.
At each prime form a monic degree-$b$ polynomial vanishing at every
allowed label, padding the product of linear factors with powers of
the variable. By CRT on its coefficients get one monic $G(Z)$ over
the integers, with lower coefficients in $[0,A_0)$.

Use the following $u+1$ integer polynomials as a lattice basis, scaling
coefficient $j$ by $(2X)^j$:
$$
 A_0 Z^i\quad(0\le i<b),\qquad G(Z)Z^i\quad(0\le i\le u-b).
$$
The determinant is $A_0^b(2X)^{u(u+1)/2}$. The
[LLL algorithm and rational factorization](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1982f/art.pdf)
give a nonzero polynomial $J$ in their integer span with
$$
 \begin{aligned}
 \log\left(\sum_i |J_i|(2X)^i\right)
 &\le \tfrac12\log(u+1)+\tfrac u4\log2
       +\frac{b\log A_0}{u+1}+\tfrac u2\log(2X)\\
 &\ll QP^{-\beta/2}(B+L)=o(QP^{-\beta/8}).
 \end{aligned}
$$
Indeed $\log A_0\ll QL$ even by counting integers, and
$\log B=L/2^{20d}=o(\beta L)$. If $n$ hits at least $h_Q$
lists, the product of the hit primes divides $J(n)$ and is at
least $Q^{h_Q}$. Thus $J(n)=0$. Extract all integer roots, take
the union over trials, deduplicate and check the original (1)
directly using binary modular powers.

### Exact implementation rules and cost

The following guards give an algorithm even below the unknown
asymptotic threshold. Any failed guard permits exhaustive testing
of the original interval. Take the empty union of bands if their
endpoint conditions select none. Require nonempty vertex sets,
positive $k,\rho$ and $Q\ge2$ for all used bins.

* Compute the average number lost to rejection and trimming over all
  ordered samples, counting every original edge of a rejected sample
  as lost. Require this average plus $T$ to be at most
  $\epsilon\rho k^d/4$. Then the proof of (6) gives at least
  $\epsilon\rho M/4$ successful samples directly.
* In each enumerated nonempty list check that each vector admits a
  step (9). Require $\sum_g(h_{Q_g}-1)<\epsilon\rho M/4$ for the
  groups before prefix choices. For the algorithm one can include
  all steps from all samples passing the size and coprimality tests,
  regardless of sign and parity. Bound (10) still applies.
* Skip a group with fewer than $h_Q$ primes. Otherwise require
  $b\le u$ and check $\sum_i|J_i|(2X)^i<Q^{h_Q}$ for every trial.
  All guards pass for large $X$ by Sections 3–6.

No real exponential or logarithm comparisons are required in the
algorithm. Every fractional exponent in the construction is rational
and all inequalities can be checked by integer powers. In particular
the endpoints of $\mathcal I$ are compared after taking $e$-th powers.
Work with $p\in(P,2P]$ throughout. Trial division, primality testing,
order computation, and finding the bands cost $P^{O(1)}$ bit
operations, including all exponents up to $B$. Each sample, residue
vector, prefix or group description is enumerated within
$P^{O(dk)}$ trials, and even multiplying these bounds a fixed number
of times costs $P^{O(dk)}$. The lattice dimensions and entry bit
lengths are $P^{O(1)}$. Since $dk=2^{O(d)}$ and
$\log P=2^{20d}\log B$, the total is (2). The guards make correctness
independent of an effective starting point for the estimates.

## 7. A consequence for large odd valuations

There is an absolute $c>0$ such that for **any** $a\in\mathbb Q^\times$,
at most (2) odd integers $1<n\le X$ satisfy
$$
 [\operatorname{disc} F_n]=[a b]\quad\text{for some integer }
 0<|b|\le\exp(c n^{1/32}).                                               \tag{12}
$$
This also bounds the number of square discriminants in all degrees.
In particular outside at most (2) odd square degrees the full product
has a prime of **odd valuation** larger than $c' n^{1/32}$ for some
absolute $c'>0$. This uses the same external zero-free theorem as §2.
Here (2) is a count, with no claim that the large prime is recovered
by the algorithm of §6.

Here are details. For odd $n$ the conductor identity gives
$[W_n]=[(-1)^{(n-1)/2}n\operatorname{disc} F_n]$ whenever nonzero.
The nontrivial roots of unity occur in complex conjugate pairs, so
$W_n>0$ in that case. For every prime $3X/4<p<9X/10$ and
$n\in[X,11X/10]$, only the monomial at $p$ survives in $L_n F_n$
modulo $p$, where $L_n=\operatorname{lcm}(1,\ldots,n)$.
The monic geometric polynomial has degree $n-1$ even and constant
coefficient one. Its resultant with this monomial is a square unit.
In particular $W_n$ is nonzero and is a square unit at every such
prime. For two solutions of (12) in the block the positive squarefree
representative $v$ of $[W_n/W_{n'}]$ satisfies
$$
 \log v\le 2\log(2X)+2c(2X)^{1/32},
$$
since the common twist cancels. Every prime in that interval splits
in $\mathbb Q(\sqrt v)$ if $v>1$.

To exclude $v>1$, weight the prime ideal sum by the tent function
$\tau(u)=\max(0,3/40-|u-33/40|)$ at $u=N\mathfrak a/X$.
Its support is $[3/4,9/10]$. Taking the second difference of the
integrated estimate in §2 at these endpoints and their midpoint,
and dividing by $X$, gives
$$
 \sum_{\mathfrak a}\Lambda_K(\mathfrak a)\tau(N\mathfrak a/X)
 = (3/40)^2 X+O(X^{31/32}(\log\Delta_K+[K:\mathbb Q])).
$$
For this quadratic field the left side is at least twice the
rational prime contribution, which by the same formula for
$\mathbb Q$ and the $O(\sqrt X(\log X)^2)$ higher powers is
$(2(3/40)^2+o(1))X$ after doubling. Since $\Delta_K\le4v$, a
sufficiently small absolute $c$ gives a contradiction. Thus all
solutions in one block have the same $[W_n]$. The signed argument in
§1 used only oddness for this fixed **product** class, so applies to
the entire block of solutions. Summation proves (12). Even $n\ge4$
have an odd discriminant valuation $1-n$ at any prime in $(n/2,n)$,
which exists by Bertrand, by the same unit computation and conductor
identity. The discriminant for $n=2$ is $-1$.

For $a=1$, if all odd valuations of $W_n$ at an odd square are at
primes $\le c' n^{1/32}$, its squarefree part has logarithm
$\le\sum_{p\le c'n^{1/32}}\log p\le 2c'n^{1/32}$ for large $n$.
Take $2c'<c$ and use (12). Also, pointwise at **any** sufficiently
large odd square, comparison of $[W_n]$ with the trivial class by
the same tent argument shows that its squarefree part is either
one or larger than $\exp(c n^{1/32})$. The first option remains the
precise obstruction.

## 8. Reproduction and limits

On Lean 4.36.0 and the pinned Mathlib run

~~~sh
lake exe cache get
lake build Yamamura.Research.SparseBandTail
python3 Yamamura/Research/check_sparse_band_decoding.py
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/sparse-audit.json
~~~

The [finite controls](../../Yamamura/Research/check_sparse_band_decoding.py)
use Python 3.12.16 and SymPy 1.14.0. Neither experiment assumes the
asymptotic parameters are valid at a small size.

* **All labels.** For $p=2371,2927,3319$, the factorizations of
  $(p-1)/2$ are $(3,5,79),(19,7,11),(3,7,79)$. All three tests are
  in the common band for $6638\le n<7113$. Use all $1\,733\,655$
  odd labels modulo twice the product of the six primes. With
  $t=\log(13/12)$ and $D_*=2$ the local exponential weights are
  rational. Test every frozen complement, neighbour subset and sign
  choice, counting both signs at the distinguished edge. The largest
  absolute correlation in 34,698 tests is $97262/15794233$, below
  $(12/13)^4/13\le t\exp(-4t)$. The eight signed lists at score
  $\ge1$ have sizes between 865,904 and 867,019. For the all-positive
  template we checked (9) with gain $11/10$ on **all** 866,427
  hits. For $n=83^2$ the actual signs are $(-,+,+)$.
* **Integer recovery with errors.** Use the same 840 distinct
  second-band primes $p=1+2rsq$ at $m=1284263$ (prime) and
  $m=1284247=347\cdot3701$, both in the third quarter. For each of
  the 21 primes $101\le q<211$ take the first 40 admissible pairs
  in the fixed ranges in the script. The prefix, i.e. parity and
  residues at all $r,s$, is supplied. For five of the 21 positions
  use the wrong final residue $n+1\bmod q$ to set signs, otherwise
  use $n\bmod q$. Flip four of the 40 signs at every position.
  Threshold 30 gives one label at each prime with exactly 16 correct.
  The two degree-one interpolation polynomials pass the strict
  coefficient bound and recover the unique degrees
  $1649331453169$ and $1649290357009$ in $[0,2\cdot10^{12}]$
  hitting at least 16 lists. There are respectively 428 and 433
  actual negative tests before the artificial sign choices, and
  no zeros. These roots are outside the residual set.

The second control exercises the interpolation with a known prefix.
It does not implement the asymptotic search over all prefixes.
The first remaining mathematical problem is to force a negative
test or a nontrivial full conductor class at **each** prescribed
residual odd square. A small enumeration bound alone permits even an
infinite sequence of exceptions.
