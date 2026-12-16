# Signed second-band concentration without a splitting-field estimate

Mathematical proof candidate for [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870),
[#871](https://github.com/porarrirr/yamamura-conjecture/issues/871)
and #1, node `signed-band-concentration`. The asymptotic claims use
classical analytic estimates and have not been formalized. Three finite
statements are checked separately in Lean.

## 1. Results and strategy

Write $D_n=\operatorname{disc}(F_n)$ and $[v]$ for the class of a
nonzero rational modulo squares. All logarithms are natural.

**Signed tests.** There is an absolute fixed $C$ such that, for all
large $X$, with $P=(\log X)^C$, $L=\log P$, one can choose a set
$\mathcal B$ of $\gg P/L^2$ primes in $(P,2P]$ in a common second band
for **all** $n\in[X,1.1X]$. For any fixed $\epsilon>0$ and any signs
$\sigma_p\in\{-1,1\}$, at most $\exp(O_\epsilon(L^2))$ integers in
that interval satisfy
$$
 \left|\sum_{p\in\mathcal B}\sigma_p
      \left(\frac{3(2^n+1)}p\right)\right|\ge \epsilon|\mathcal B|. \tag{1}
$$
The bound is uniform in the prescribed signs. The exceptional set may
depend on them. Zeros occupy $o(|\mathcal B|)$ positions for each
integer. Thus for all but $\exp(O_\epsilon(L^2))$ odd square degrees
in the interval, each sign occurs at least $(1/2-\epsilon)|\mathcal B|$
times. Taking the negative sign gives genuine `OddSquare.Detects`
certificates, including when $p$ divides the root. For **both** prime
and composite roots this yields at most
$\exp(O((\log\log X)^2))$ residual roots up to $X$.

**Discriminants.** For every $B>0$, uniformly in $c\in\mathbb Q^\times$,
$$
 \#\left\{1<n\le X:\ n\text{ odd},\
 [D_n]=[c b]\text{ for some integer }0<|b|\le n^{B\log\log(3n)}\right\}
 \le \exp(O_B((\log\log X)^2)).                         \tag{2}
$$
In particular, among **all** degrees $1<n\le X$ at most this many
have square discriminant. The cutoff on $b$ concerns the height of a
representative, not the number of its prime factors. For example with
$c=1$, if $b$ is supported on primes $\le A\log n\log\log n$, its
squarefree representative satisfies the height cutoff with $B=2A$ for
large $n$. Consequently outside the displayed exception bound each
odd degree has an actual odd valuation above that prime threshold.

The starting points are [#688](https://github.com/porarrirr/yamamura-conjecture/pull/688),
the [adaptive sieve](https://github.com/porarrirr/yamamura-conjecture/blob/dc922d2ccb73d04f82a785f30f0129308f90729d/research/strategies/adaptive-two-factor-band2.md)
and [dense graphs](https://github.com/porarrirr/yamamura-conjecture/blob/dc922d2ccb73d04f82a785f30f0129308f90729d/research/strategies/dense-two-factor-band2.md)
of #927. We remove its splitting input (K) by allowing a composite
coordinate. Neither coordinate alone needs to have order above
$\sqrt p$. The key is a four-corner average over the **joint** order.
A sampled table handles arbitrary fixed bias. Finally a first-band
large sieve compresses the many possible twists in (2). Section 5a also gives a deterministic algorithm for listing the
exceptions to (1), using interpolation after separating shared factors.
We use no GRH or Dedekind-zeta input.

## 2. Prime supply

Choose small fixed positive constants, in the following order:
$\eta$ sufficiently small, $\theta$ sufficiently small in terms of
$\eta$, $\delta$ sufficiently small in terms of $\theta,\eta$, and
$0<\rho<\delta/10$. Take $C$ sufficiently large after these choices.
All limiting assertions are for these constants fixed. We specify
below where an implied constant needs to be absolute.

Put $A=\log(X/2)$ and take the disjoint intervals
$$
 I_e=(\exp((A-\log(5/4))/e),\exp(A/e)],\qquad
 5P/4\le\exp(A/e)\le7P/4
$$
for positive integers $e$. They lie in $(P,2P]$ for large $X$.
There are $\asymp A/L^2$ of them, each of length $\asymp PL/A$,
with total length $W\asymp P/L$. Disjointness follows from
$A>(e+1)\log(5/4)$. Every prime in the union satisfies
$2p^e\le X$ and $3p^e>1.2X$ for its own $e$.

Write $\mathcal U$ for the primes in $[L^{1.55},L^{1.85}]$ and
$j$ for an unordered product of two **distinct** members. Let $h$
run over even integers at most $P^\rho$ with no prime divisor in
$\mathcal U$. Put $f=hj$, so $f\le P^{2\rho}$ and these representations
are unique. We have
$$
 F_*=\sum_f 1/\varphi(f)\asymp_\rho L.
$$
Indeed $\sum_j 1/j\asymp1$ by Mertens, and the harmonic sum over
even $h$ loses at most a proportion $\sum_{b\in\mathcal U}1/b+o(1)
=\log(1.85/1.55)+o(1)<1$. For the upper bound use
$\sum_{v\le Z}1/\varphi(v)\ll\log(2Z)$ by expanding $v/\varphi(v)$.

Call an integer rough if all its prime factors exceed $z=P^\theta$,
including 1 by convention. Mark a prime
$P^{1/2-2\eta}<u\le P^{1/2-\eta}$ and count
$$
 p=1+f N\in\bigcup I_e,\quad p\text{ prime},\quad N\text{ rough},\quad u\mid N.
$$
Here $2\rho<\theta$, so $f$ is exactly the part of $p-1$ supported
on primes at most $z$. There are at most two markings $u$ for each $p$.

### Sieve details

We use the following elementary version of the fundamental lemma.
For sieving by at most three forbidden classes per prime $\ell\le y$,
with local densities $g(\ell)\le 3/\ell$ or $1/(\ell-1)$ and
$g(\ell)<1$, the independent product $\prod(1-g(\ell))$ gives upper
and lower bounds up to absolute factors, plus errors from squarefree
moduli $\le y^{C_0}$ with coefficient $O(1+\log\log y)$, for an
absolute $C_0$. Here primes where no class is forbidden have density
zero. For the upper bound small primes can always be omitted.
To see this, group primes by
$y^{2^{-i-1}}<\ell\le y^{2^{-i}}$. In each group use the upper and
lower inclusion-exclusion truncations $U_i,L_i$ of orders $2(i+K)$
and $2(i+K)-1$. Sandwich the indicator between $\prod U_i$ and
$\prod U_i-\sum_i(U_i-L_i)\prod_{j\ne i}U_j$. The independent mass
of the difference in group $i$ is at most $M^{2(i+K)}/(2(i+K))!$
for absolute $M$ by Mertens. Each group product is bounded below
absolutely in the applications (positive small-prime factors are
bounded away from zero). Choose $K$ so the sum of the relative
errors is below $1/4$. Expansion gives the assertion with
$C_0=\sum_i 2(i+K)2^{-i}$. For integer intervals the remainder per
modulus $d$ is $O(3^{\omega(d)})$. Thus on intervals of length
$\ge P^{0.4}$ we can sieve up to $P^{c_0}$ for a sufficiently small
absolute $c_0$, with negligible errors.

For marked primes, sieve $N$ by forbidding $\ell\mid N$ for
$\ell\le z$. For squarefree $t$ the progression modulus is $fut$.
Relative to modulus $fu$, its density is multiplicative in $t$,
with local factors $1/\ell$ if $\ell\mid f$ and $1/(\ell-1)$
otherwise. The prime 2 divides $f$. Thus the product is at least
an absolute constant times $1/(\theta L)$.

Here we use [Perelli–Pintz–Salerno, pp. 529–530](https://www.numdam.org/article/ASNSP_1984_4_11_4_529_0.pdf)
with $x=2P$, interval exponent $1-\eta/5$ and level $1/2-\eta/2$.
The latter is strictly below the interval exponent minus $1/2$.
Choose $C_0\theta+2\rho<\eta/2$ and $1/C<\eta/10$.
Partition the $I_e$ into pieces of length at most $x^{1-\eta/5}$,
including their remainders. There are $O(W/x^{1-\eta/5})$ pieces.
The summed error for Chebyshev weights over the union is
$O_D(W/L^D)$ for any fixed $D$. Removing prime powers costs
$O(P^{1-\eta/2}L^2)$ even with the crude per-modulus estimate.

The representation multiplicity of each modulus $v=fut$ is
at most $\tau(v)^2$. These weights are harmless: up to $L^B$ use
the preceding estimate with an increased log saving. For higher
multiplicities use the trivial Chebyshev bound $O(PL^2/v)$ including
the main term, and $\sum_{v\le 2P}\tau(v)^4/v\ll L^{16}$
by the Euler product, taking $B$ sufficiently large. This also
absorbs the truncation coefficients. Since $\sum_u1/(u-1)\asymp\eta$,
division by $\log p\asymp L$ leaves at least
$$
 c\,\eta W F_*/(\theta L^2)                              \tag{3}
$$
marked primes with an absolute $c>0$.

### Removing bad factorizations and orders

The following costs are compared to (3) before fixing the small
constants. The constants in the comparisons are absolute.

* Exclude any prime factor $v>P^{1/2-\eta}$ of $N$. Write $N=u v w$,
  so $w\le 2P^{3\eta}$ is rough. For fixed $f,u,w$, sieve $v$
  and $1+fuwv$ for primality on the rescaled intervals. Their lengths
  exceed $P^{0.4}$ for small $\eta$. Sieving to $P^{c_0}$ gives
  $O(W/(\varphi(fuw)L^2))$: the missing forbidden class
  at primes dividing $fuw$ costs
  $O(fuw/\varphi(fuw))$ by the local product. More explicitly, there
  is only the zero class when the coefficient vanishes, and two
  distinct classes otherwise. Since the rough $w$ have
  $\sum_{w\le2P^{3\eta}}1/\varphi(w)\ll1+\eta/\theta$ by the Euler
  product over primes $>z$, the relative loss is $O(\theta+\eta)$.
* Exclude $N$ with a divisor $d$ in $[P^{1/2-\delta},P^{1/2+\delta}]$.
  For each rough $d$ in this range write $N=d v$ and sieve
  $v,1+fdv$ only to $z$, using roughness and primality. The same
  bound is $O(W/(\varphi(fd)\theta^2 L^2))$. On any dyadic interval
  of length $D\asymp P^{1/2+O(\delta)}$ the number of rough integers
  is $\ll D/(\theta L)$ by the one-class sieve. Also $d/\varphi(d)$
  is at most 2 for large $P$, since there are boundedly many prime
  factors, all $>z$. Thus $\sum_d1/\varphi(d)\ll\delta/\theta$ for
  large $P$. The two possible markings cost a constant factor.
  The relative loss is $O(\delta/(\eta\theta^2))$.
* Discard nonsquarefree $N$ by the bound
  $\sum_{i>z}2P/i^2\ll P^{1-\theta}$. Discard primes with
  $\operatorname{ord}_p(2)\le P^{1/2-\delta/2}$ by counting prime
  divisors of $\prod_{i\le P^{1/2-\delta/2}}(2^i-1)$, at most
  $O(P^{1-\delta})$ by size.

Choose the constants so the first two losses together are below
$1/2$, with $\theta<c_0$. Forget the marking $u$. The resulting
set $\mathcal B$ has size $\gg P/L^2$, and $\ll P/L^2$ by the
prime count over the union. If $D$ is the part of
$\operatorname{ord}_p(2)$ supported on $N$, then
$D>P^{1/2-\delta/2}/f>P^{1/2-\delta}$, hence $D>P^{1/2+\delta}$.
Every prime factor of $N$ is at most $P^{1/2-\eta}$. Choose the least
prime $r\mid D$ and put $s=N/r$. Both $r$ and $D/r$ exceed $P^\theta$,
and $s$ is squarefree and rough. This is where a composite second
coordinate replaces the need for (K). A zero in (1) implies $r\mid n$
since $r$ is odd. There are $O(\log X)$ choices of such $r$ per
input and $O(P^{1-\theta})$ primes per choice, giving the claimed
negligible count for large $C$.

## 3. Enough dense tables for a biased sum

Each selected prime has a fixed representation $1+h j r s$.
We must control the number of different $j$ on the same pair $(r,s)$.
We give the details since discarding repeated pairs without a bound
could lose the whole bias.

Bin $j$ in dyadic intervals $[J,2J)$. Put $l=\log L$ and let
$\mathcal J_J$ be the allowed multipliers in one bin, so
$|\mathcal J_J|\ll J/l$ by the prime number theorem, summing over the
first prime factor. Write $w_{h,J}(N)$ for the number of selected
$j\in\mathcal J_J$ giving this $h,N$, with $N$ rough. For
$F(v)=\prod_{q\mid v,\ q\ {\rm prime}}(1+10/q)$ we claim
$$
 \sum_N w_{h,J}(N)(w_{h,J}(N)-1)
 \ll_\theta \frac{P J}{h L^5 l^2} F(h).                  \tag{4}
$$

First fix distinct $j,k$ in the bin. As in the dense graph argument
of #927, both $1+h j N$ and $1+h k N$ belonging to the union of
intervals cuts out real length $\ll P/(h J L^2)$ and $O(A/L^2)$
components. Indeed in $t=\log(1+h j N)$ the conditions imply
$$
 \|A/t\|\ll 1/L,\quad
 \|A/(t+c)-A/t\|\ll 1/L,\quad c=\log(k/j),\quad
 1/(2J)\le |c|\le\log2,
$$
where $\|\cdot\|$ is distance to the nearest integer.
Replacing $\log(1+h k N)$ by $t+c$ costs $O(1/P)$ in its argument.
The derivative of the second phase has magnitude $\asymp A|c|/L^3$
tending to infinity and constant sign. Its near-integer set has
length $O(1/L)$ and $O(1+A/L^3)$ components. On each component of
length $v$ the first condition costs $O(v/L+L/A)$ in length by
monotonicity and the derivative $\asymp A/L^2$ in magnitude. Sum
and use $dN/dt\ll P/(hJ)$. The stated bound on the number of actual
components follows by combining the original interval endpoints.

Cover the components by intervals of length $P^{0.8}$, still of total
length $O(P/(h J L^2))$. Sieve $N,1+h j N,1+h k N$ up to $z$.
Outside the primes dividing $6hjk(j-k)$ three different classes are
forbidden. At exceptional primes one can keep just the class zero.
The sieve in Section 2 gives
$$
 \ll_\theta \frac{P}{hJ L^5} F(h)F(j)F(k)F(|j-k|)
$$
possibilities. The factors $F(j),F(k)$ are bounded. For fixed $j$,
$\sum_{k\ne j}F(|j-k|)\ll J/l$ over this bin. To check this expand
$F(v)=\sum_{d\mid v}\mu^2(d)10^{\omega(d)}/d$.
For $d\le L^{1/2}$ all factors of $j$ and $k$ are coprime to $d$.
Writing $k=bc$, apply
[Brun–Titchmarsh](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)
to $c\equiv j/b\bmod d$ on $[J/b,2J/b)$, and sum $1/b$ over
$\mathcal U$. As $J/b\gg L^{1.25}$, this gives
$O(J/(\varphi(d)l))$ choices. The corresponding coefficient sum
converges by Euler product. For larger $d\le J$ use $O(J/d)$
choices and $10^{\omega(d)}\ll d^{1/2}$. This proves (4).

For a sufficiently large constant $K_\epsilon$, delete the terms on
pairs $(h,N)$ in each bin with
$w_{h,J}(N)>K_\epsilon J/(L^2 l)$. By (4) their total number is
$$
 \ll_\theta\sum_{h,J}\frac{P F(h)}{K_\epsilon h L^3 l}
 \ll_\theta \frac{P}{K_\epsilon L^2}
$$
since there are $O(l)$ bins and $\sum_{h\le P^\rho}F(h)/h\ll L$
by expansion. Make this less than $\epsilon|\mathcal B|/2$.
No deletion depends on the input $n$.

Bin $r,s$ dyadically with lower ends $R,S$. For each $h,J,R,S$
lay out the edges $(r,s)$ in at most
$\lceil K_\epsilon J/(L^2 l)\rceil$ tables with no repeated pair
per table, by ordering the multipliers of each pair. Use *all*
primes in the row bin and *all* rough integers in the column bin,
and pad missing edges by zero. The table area is $\ll_\theta RS/L^2$
by the one-class sieve. For a column bin starting at $S$ it suffices
to sieve only to $\min(z,S^{1/(4C_0)})$, whose logarithm is
$\gg_\theta L$ since $S\ge P^\theta/2$. This gives the area bound
even for a short bin. There are $O(L)$ bin pairs per $h,J$ since
$RS\asymp P/(hJ)$. Total area is therefore
$$
 \ll_{\epsilon,\theta} \sum_{h,J}
 \frac{J}{L^2 l}\, L\,\frac{P}{hJ L^2}\ll_{\epsilon,\theta} P/L^2.
$$
Hence (1), after possibly negating all signs, implies that some
table has signed sum at least $8\gamma$ times its area for a fixed
$\gamma>0$ depending on $\epsilon$ and the fixed constants. We may
ignore empty tables. We take row and column bins with $R,S\ge P^\theta/2$.
If the rough column bin has too few elements for a lower bound, pad
it with distinct unused formal labels up to $\lceil S/L\rceil$ and
use zero functions there with the single label 0. Such columns cannot pass a positive score
threshold with the approximation in Section 5. The area estimate is
unchanged. The prime number theorem gives $\gg R/L$ rows.

## 4. The four-corner estimate

Fix a table and a residue $n\bmod h\Lambda$, where
$\Lambda=\operatorname{lcm}(1,\ldots,\lfloor L^{1.85}\rfloor)$.
Each $j$ divides $\Lambda$, and $\log(h\Lambda)=O(L^{1.85}\log L)=o(L^2)$.
For the edge $p=1+hjrs$ apply CRT in the exponent to the pairwise
coprime factors $hj,r,s$. With $x=n\bmod r$, $y=n\bmod s$ its sign is
$$
 f_{rs}(x,y)=\sigma_p\chi_p(3(1+a b^x g^y)),
 \qquad \operatorname{ord}(b)=r,\quad\operatorname{ord}(g)=D/r .
$$
Here $a$ is fixed, and $b,g$ are powers of 2 by the respective CRT
idempotents. We keep the entire range $y\bmod s$. The map
$(x,y)\mapsto b^x g^y$ is uniform on a group of size $D$.

For independent uniform $x,x',y,y'$ the mean of
$f(x,y)f(x',y)f(x,y')f(x',y')$ is nonnegative and
$$
 \ll 1/r+r/D+\sqrt p/D \ll P^{-\delta}.                 \tag{5}
$$
Indeed the ratios $B=b^{x'-x},G=g^{y'-y}$ are independent of the
base point. Unless either is 1, the multipliers $1,B,G,BG$ are
distinct by coprimality. Pull the base point back through
$t\mapsto t^{(p-1)/D}$ on $\mathbb F_p^\times$. The four binomials
are separable with disjoint roots. The
[Weil bound for quadratic character sums](https://people.cs.uchicago.edu/~laci/reu02/paley.pdf)
for their product, of degree $4(p-1)/D$, proves (5) after normalization.
The two exceptional probabilities are $1/r$ and $r/D$.

For **any** $B_s\subseteq\mathbb Z/s$ of size $>sP^{-\alpha}$,
where $\alpha=\delta/8$, Cauchy–Schwarz and (5) give
$$
 \mathbb E_x\left(\mathbb E_{y\in B_s}f_{rs}(x,y)\right)^2
 \ll \frac{s}{|B_s|}P^{-\delta/2}\ll P^{-3\delta/8}.      \tag{6}
$$
In detail, expand the square, then apply Cauchy–Schwarz on $B_s^2$
to the inner products over $x$, extending the sum of their squares
to all of $(\mathbb Z/s)^2$. This finite step is
[SignedBandCorner.restricted](../../Yamamura/Research/SignedBandCorner.lean).
Zero edges also obey (6).

## 5. Uniform sampling and two lists

Let $U,V$ denote the row and column sets. For an exceptional $n$
put $x_r=n\bmod r$, $y_s=n\bmod s$, and
$F_s(y)=\mathbb E_{r\in U}f_{rs}(x_r,y)$. Thus
$\mathbb E_s F_s(y_s)\ge8\gamma$. By sampling $O_\gamma(L)$ uniform
rows independently with replacement there is a table $g_s(y)$ of
sample means within $\gamma$ of $F_s(y)$ **simultaneously** for all
$s,y$. This follows from [Hoeffding's inequality](https://doi.org/10.1080/01621459.1963.10500830)
and a union bound over $O(P^2)$ entries. Only the sampled row labels
and their $x_r$ need to be recorded. There are $\exp(O_\gamma(L^2))$
descriptions including the choice of table, global sign and initial
residue. There is no assumption of independence among the primes.

For each description set $B_s=\{y:g_s(y)\ge3\gamma\}$, calling it long
if $|B_s|>sP^{-\alpha}$. The following alternatives hold.

1. At least $2\gamma|V|$ columns satisfy $y_s\in B_s$ with a short list.
2. There are at least $2\gamma|V|$ long lists, and at least
   $\gamma|U|$ rows satisfy
   $\mathbb E_{s\ {\rm long}}\mathbb E_{y\in B_s}f_{rs}(x_r,y)\ge\gamma$.

Indeed at least $4\gamma|V|$ actual entries have $F_s(y_s)\ge4\gamma$,
so are listed. If fewer than half this number are short, use
$F_s(y)\ge2\gamma$ throughout each long list and average in the other
order. See [SignedBandLists.alternative](../../Yamamura/Research/SignedBandLists.lean).
A padded column has $F=0$ and empty list. In case 2, Jensen and (6)
bound the number of qualifying $x$ on **each** row by
$O_\gamma(rP^{-3\delta/8})$. Hence either side gives lists for
$\gg_\gamma Z/L$ potential moduli in $[Z,2Z)$, $Z=R$ or $S$,
each list of size at most $M\ll_\gamma ZP^{-\alpha}$, and a fixed
positive fraction of the lists met by every input of that case.
In the first case, replace all long lists by empty lists. Ignore
formal columns when counting moduli. In this case at least
$2\gamma|V|$ real columns were met, so removing formal columns
preserves both the lower bound on the number of moduli and the
positive fraction of hits.

Here is the necessary change to the larger sieve for composite moduli.
A nonzero difference of two inputs has size $\le 2X$. It has at most
$O(\log X)$ prime factors with multiplicity. A real modulus in either
bin has at most $k_0=\lceil 2/\theta\rceil$ prime factors since it is
rough and $\le 2P$. Thus at most $O_\theta((\log X)^{k_0})$ distinct
listed moduli can divide the difference. For $T$ inputs and $N_0$
lists, sum the squared occupancy counts over the allowed residues.
Cauchy–Schwarz and pair counting give
$$
 c_\gamma T^2N_0/M\le TN_0+O_\theta(T^2(\log X)^{k_0}).
$$
Choose $C\alpha>2k_0$ in addition to the earlier conditions.
Since $N_0/M\gg_\gamma P^\alpha/L$, we get $T=O_\gamma(M)$.
Summing over descriptions proves (1). The use of the degree itself
as the input avoids any bound on square-root multiplicities.

## 5a. Recovering the exceptional degrees

There is also a deterministic algorithm for listing exactly the
integers satisfying (1) for a specified pattern and fixed rational
$0<\epsilon\le1$, in $\exp(O_\epsilon((\log\log X)^2))$ bit operations
for all sufficiently large integer $X$. In particular the positive
pattern with $\epsilon=1/2$ gives a **superset** of the residual odd
squares in the block. One can filter it for odd squares, the dyadic
condition and the absence of negative signs in $\mathcal B$. A
survivor of this finite bank need not survive all second-band tests.

For the algorithm choose the constants rational, $C$ integral and
$C\alpha>8k_0$. One can use $P=\lceil\log_2 X\rceil^C$ throughout
and replace $L$ in the endpoints defining $\mathcal U$ by the bit
length of $P$. This affects only constant factors and leaves the
limiting reciprocal sum unchanged. The endpoints of $I_e$ can be
tested by raising rational inequalities to integer powers. Trial
division up to $2P$, the order computations, and forming the tables
cost polynomial time in $\log X$. For the deletion cutoff use bit
lengths in place of $L,l$ and increase $K_\epsilon$ by a constant
factor. Fix a sufficiently small rational $\gamma$. Enumerate all
the descriptions in Section 5, including **all** sampled labels,
whether or not the approximation is good for any input. Form both
sets of lists, using empty row lists when there are no long columns.
The construction takes polynomial time per description. For each
exceptional input there is a description and side giving
$\gg_\epsilon Z/L$ hits on distinct squarefree moduli, each list
having density $\ll_\epsilon P^{-\alpha}$.

**Reducing overlapping moduli to primes.** Group moduli by the
number $k\le k_0$ of prime factors in increasing order and the dyadic
bins $[Q_i,2Q_i)$ of those factors. For the particular input, one
group accounts for $\gg_\epsilon Z/L^{k_0+1}$ hits. Regard its lists
as subsets of the product of the $k$ prime residue spaces. In a hit,
take the successive ratios of the numbers of completions along the
input's prefixes, starting at the list size and ending at 1. Their
product is the reciprocal of the list size. With
$\beta=\alpha/(2k_0)$, at least one ratio is at least $P^\beta/q_i$:
otherwise the list size exceeds $q_1\cdots q_k/P^{k\beta}$.
At a fixed prefix, at most $q_iP^{-\beta}$ labels can attain this
ratio since the child counts sum to the parent count.

Choose a common position $i$ by pigeonholing. Fix all other prime
factors by pigeonholing again, with at most $O_\theta(Z/Q_i)$
choices since $\prod Q_j\le 2Z$. **No further loss** is needed to
fix the input's residues on the earlier factors. For that input
these residues are the same in every remaining modulus. The
algorithm tries every such prefix. This leaves a trial for which
$\gg_\epsilon Q_i/L^{k_0+1}$ distinct primes $q_i$ have the input
on their short list of labels from the ratio test. This reduction
also handles $k=1$. All group, position, factor and prefix choices
together cost only $P^{O_\theta(1)}$ per description.

**Prime lists.** Here is the short interpolation argument for
completeness. It is a special case of the ideas of
[Guruswami, Sahai and Sudan on CRT codes](https://web.cs.ucla.edu/~sahai/work/web/2000%20Publications/GSS00.pdf).
Put $Q=Q_i$, $M=\lceil 2QP^{-\beta}\rceil$ and
$d=\lceil QP^{-\beta/2}\rceil$. Thus $M\le d$ for large $P$ since
$Q\ge P^\theta/2$. Write $A_0$ for the product of the trial primes.
At each prime make a monic polynomial of degree $M$ vanishing on
the listed residues, padding by powers of the variable. Combine
the coefficients by CRT into a monic $H(T)$ of degree $M$.

Use the integer polynomials
$
 A_0 T^j\quad(0\le j<M),\qquad H(T)T^j\quad(0\le j\le d-M).
$
Scale coordinate $j$ of their coefficient vectors by $(2X)^j$.
This triangular lattice has determinant
$A_0^M(2X)^{d(d+1)/2}$. By
[Lenstra–Lenstra–Lovász, Sections 1–3](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Lovasz/LovaszLenstraLenstrafactor.pdf),
in polynomial time we obtain a nonzero polynomial $J$ in this span
with integer coefficients in the displayed basis and
$
 \log\max_{|t|\le2X}|J(t)|
 \ll d\log X + MQ L/d
 \ll QP^{-\beta/2}\log X.
$
Indeed the Euclidean norm bound is $2^{d/4}$ times the determinant
to the power $1/(d+1)$, and evaluation costs at most another
$\sqrt{d+1}$. The last bound is $o(Q/L^{k_0})$ by the choice of $C$.
The product of the primes hit has log $\gg_\epsilon Q/L^{k_0}$ and
divides $J(n)$, hence $J(n)=0$. List its integer roots by
polynomial-time rational polynomial factorization. All dimensions
and coefficient bit lengths are polynomial in $\log X$.

Take the union over all trials, remove duplicates and verify (1)
directly on the output. This proves the stated algorithmic bound.
The algorithm is asymptotic and the constants are large. It is
independent of any assumption about the density of the survivors.

## 6. Compressing the twists

For odd $n$ let $W_n$ be the full integer conductor product. Then
$$
 [W_n]=[(-1)^{(n-1)/2}nD_n].
$$
This follows from
[the exact identity](../../Yamamura/Research/TruncatedLogConductorProduct.lean).
At a second-band prime $p\ge5$ the residue of $W_n$ equals
$(2^n+1)/3$ times a nonzero square. This is the two-term coefficient
reduction and the geometric resultant, since $F'_n=\sum_{i<n} X^i$.
[SignedBandProduct.residue](../../Yamamura/Research/SignedBandProduct.lean)
proves directly that $W_n=d z^2$ over the integers implies
$3(2^n+1)=d w^2$ over $\mathbb F_p$. This covers $p\mid n$ and
zeros. For a fixed rational class $[W_n]$ take its signed squarefree
integer representative $d$, so $z$ is integral by valuations.
Take $\sigma_p=(d/p)$ when nonzero and 1 otherwise. Then every
nonzero term contributes $+1$, and the zeros are negligible. Hence
each class has at most $\exp(O(L^2))$ odd inputs in the interval.

Now restrict to $X\le n\le1.1X$, allowing $|b|\le X^{B\log\log X}$
in (2). If the set is nonempty fix one solution $n_0,b_0$. All
possible ratios $[W_n/W_{n_0}]$ have **positive** squarefree
representatives $e\le Q/4$, where
$Q=16X^{2+2B\log\log X}$. Indeed the common twist $c$ cancels and
the full products are positive by conjugate pairing. For a prime
$3X/4<p<9X/10$, the only surviving coefficient of $L_nF_n$ modulo
$p$ is that at $p$. The geometric polynomial has even degree and
constant term one, so $W_n$ is a square unit there, including for
$n_0$. Thus the primitive quadratic character of $e$ is 1 on this
whole set $\mathcal A$ of primes. This is the first-band constraint
used here. It does not require knowing the large representative of
the prescribed twist.

For clarity set $k=\lceil 2\log Q/\log X\rceil$. The coefficients
$a_v$ counting ordered products of $k$ members of $\mathcal A$ vanish
above $X^k$ and satisfy $\sum a_v^2\le k!|\mathcal A|^k$ by unique
factorization. Each possible $e$ gives a different primitive
character of conductor at most $Q$, including the trivial character,
with sum $\sum a_v\chi_e(v)=|\mathcal A|^k$. The
[multiplicative large sieve](https://kskedlaya.org/ant/chap-largesieve2.html)
bounds the number of possibilities by
$$
 (X^k+Q^2)k!/|\mathcal A|^k
 \ll 2k!(O(\log X))^k = \exp(O_B((\log\log X)^2)).
$$
Apply the single-class bound to each possible $[W_n]$. The cutoff in
(2) on one such block is covered by replacing $B$ by $2B$ for large
$X$. Sum over geometric blocks, absorbing $O(\log X)$ into the bound.
For even $n\ge4$ take a prime $n/2<p<n$ by Bertrand. The geometric
resultant is again a unit, so the discriminant has odd valuation
$1-n$. For $n=2$ the discriminant is $-1$. This proves the claimed
square-discriminant bound in all degrees.

## 7. Verification boundary

The three Lean results isolate the finite inequalities and congruence.
The prime supply, Weil bound, probability estimates, list recovery
and asymptotic counts are paper arguments. To reproduce the finite controls run
`python3 Yamamura/Research/check_signed_band.py` and
`lake build Yamamura.Research.SignedBandCorner Yamamura.Research.SignedBandLists Yamamura.Research.SignedBandProduct`.

The exponent $C$ chosen by the proof can be very large. This is not
a practical search cutoff. In particular a single exceptional $n=m^2$
can pass every test in (1). The first missing pointwise step is to
force a nonsquare at **each** surviving odd square, by a test outside
the chosen family or by ruling out the exceptional input itself.

### Finite controls

Python 3.12.16 with SymPy 1.14.0. For the common first-exponent band
of $10000\le n\le11000$, take all $p\equiv3\bmod4$ with
$N=(p-1)/2$ squarefree with at least three prime factors and
$D=\gcd(N,\operatorname{ord}_p(2))>\sqrt p$ with at least two.
Here $f=2$, $r$ is the least prime of $D$, and $s=N/r$.
There are 18 composite-column tests, 7 with $D<N$. The script checks
all 39,214 odd exponent residues (38 zeros), the four-corner upper
bound with Weil constant 4, and 11 restricted lists per test.
Separately all $2^{12}$ binary three-by-four arrays are scanned for
the stated score cutoff, with a second label of opposite sign per
column. The two perturbations and two list cutoffs give 158 instances
on each side of the alternative. These tests concern finite formulae,
without claiming that the asymptotic sieve applies at these sizes.

For the interpolation step run `python3 Yamamura/Research/check_signed_lists.py`
with the same versions. The synthetic moduli are $11q$ for all
12 primes $101\le q\le157$. Each list has 22 entries. All 11
prefixes modulo 11 give lists of size two modulo each $q$, with
three corrupted positions per prefix. A degree-four polynomial
is checked for vanishing on the listed residues at each prime
and for the strict evaluation bound against the product of the
nine smallest primes. The 22 integers hitting at least nine lists
are recovered exactly, checked against all $0\le n\le40000$.
This is a control of the last step with overlapping moduli. It
does not implement the full asymptotic construction.
