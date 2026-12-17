# Simultaneous tests on scaled divisors at one prescribed degree

For [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871)
and [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870).
The asymptotic assertions are paper proof candidates. The polynomial
step in §3 is [checked in Lean](../../Yamamura/Research/ScaledDivisorSigns.lean).
No GRH assumption is used.

## 1. What the estimates give

For an odd positive integer $n$ fix the **same** polynomial
$A_n=\operatorname{lcm}(1,\ldots,n)F_n$ throughout. Put
$$
 R_d(n)=\operatorname{Res}(\Phi_d,A_n),\qquad
 V_s(n)=\prod_{d\mid s,\ d>1}R_d(n),\qquad V_1(n)=1 .
$$
Only odd positive $s$ are used. The indices need not divide $n$ for
the local formula. For the discriminant use $s=n=m^2$, $m$ odd.
Write $[a]_{>Y}$ for the vector of parities $v_\ell(a)\bmod 2$
at primes $\ell>Y$, for a positive integer $a$.

Fix $A,D>0$, let $X$ be large, and write
$$
 I=[X,1.1X],\quad u=\log\log X,\quad H=(\log X)^A,\quad
 h=\lfloor u^2\rfloor,\quad Y=D\log X\log\log X .
$$
All logarithms are natural. We can increase $A$ if needed. Constants in
$E=\exp(O_{A,D}(u^2))$ below can differ from line to line.

**Simultaneous statement.** Choose any list $\mathcal B$ of at most $h$
distinct positive odd integers at most $H$. Outside at most $E$ odd
integers $1\le t\le 2X$, the following holds simultaneously at **every**
odd $n\in I$. The $|\mathcal B|$ columns
$$
             [V_{bt}(n)]_{>Y},\qquad b\in\mathcal B,
$$
are independent modulo the span of **all** $[R_d(n)]_{>Y}$ for odd
$1<d\le h$. The ambient degrees can even be chosen separately for the
moving columns. A single common degree suffices for the low columns.
There is also a version uniform in the choice of $\mathcal B$ with
$|\mathcal B|\le\lfloor u\rfloor$.

**Pointwise consequences.** At any one specified odd $n\in I$ the
following statements hold, including if $n$ is an odd square passing
every second-band test.

* For $B=\operatorname{lcm}(\mathcal B)\mid n$, there are at most $E$
  exceptions among **divisors $t$ of $n/B$** to simultaneous independence
  above. For example if $\mathcal B$ consists of all the divisors of $B$,
  with $B\le H$ and $\tau(B)\le h$, the columns are indexed by $bt$
  for $b\mid B$. Group the packets by the least $b\mid B$ with $d\mid bt$
  for $d\mid Bt$, $d>1$. This least $b$ is $d/\gcd(d,t)$, also when
  $B,t$ share primes. Each $V_{bt}$ is the product of the groups labelled
  by divisors of $b$. The groups themselves are therefore independent
  in the same quotient by triangularity.
* Let $U_n$ be the span of the low columns above. For any one coset
  modulo $U_n$, at most $E$ of the $[V_t(n)]_{>Y}$, $t\mid n$, lie in
  that coset. Consequently the image of the actual conductor matrix
  on $d\mid n,\ d>1$, reduced modulo $U_n$ and restricted to rows
  $\ell>Y$, has binary rank at least
  $$
              \log_2\tau(n)-O_{A,D}((\log\log n)^2).           \tag{1}
  $$
  This follows by counting the $2^r$ vectors in an $r$-dimensional
  binary space. The coset can depend on $n$. No union bound over
  its possible representatives is needed.
* The same rank estimate with the same order of error holds after
  discarding **any** set of primes of total log weight at most
  $D\log X\log\log X$, even different sets for different inputs in
  the fibre estimate of §5. For fixed $n$ and a fixed deleted set the
  projection is linear. If $V_n(n)$ is a square, at least the number
  in (1) of distinct undeleted primes must each be odd on **two or
  more** actual conductors. Indeed each nonzero row has even weight.
  The rank bound is nonvacuous, for instance at the square of the
  product of the first $k$ odd primes, where it is
  $k\log_2 3-O((\log k)^2)$.

**Top groups.** Outside at most $E$ degrees $n\in I$, for *every*
odd $B\mid n$ with $B\le H$ and $\tau(B)\le h$, the preceding
grouping with $t=n/B$ gives independence. In particular its total
product is $V_n(n)$. For each $B$ apply the first assertion to
$t=n/B$ and take a union over at most $H$ choices. For a fixed
odd square core $B$ and $n=Bq^2$ this controls the joint classes
$V_{bq^2}(n)$ for $b\mid B$, uniformly except for $E$ possible $q$.
The exponent $q^2$ is shared. Relations mixing $q$ and $q^2$ are
a separate question.

**Limits.** The integer $t=n/B$ could be among the exceptions for
every such $B$. Even in (1) the all-ones vector could represent a
relation. For prime roots the numerical lower bound in (1) is vacuous.
No residual root is asserted to exist. The invalid step would be to
replace “all but $E$ divisors” by “the top divisor”.

### Relation to earlier work

The [signed concentration argument of #945](https://github.com/porarrirr/yamamura-conjecture/blob/e8db6763b0f1adc659a99559a061c175aec15cbc/research/strategies/signed-band-concentration.md)
treats a single exponent. Its conclusion on individual signs does
not imply a bound on their product. We use its two coordinates,
four corners, sampling and first-band argument. Below we give a
variant with one dense table and smooth multipliers, and prove the
additional nondegeneracy needed for arbitrary subproducts with growing
slopes. The [divisor basis of #951](https://github.com/porarrirr/yamamura-conjecture/blob/4e58982897824b803e5bf854a81a305b21b87a1b/research/strategies/divisor-sign-transfer.md)
explains the role of $V_s$. For comparison, [#923](https://github.com/porarrirr/yamamura-conjecture/pull/923)
also separates different powers of the variable prime in a density-one
result. [#922](https://github.com/porarrirr/yamamura-conjecture/pull/922)
bounds rank at a prescribed degree over characteristic zero. Here
the pointwise rank is over $\mathbb F_2$.

## 2. One table of primes

Write $P=(\log X)^C$, $L=\log P$ with $C$ sufficiently large depending
on $A$. We prove the supply statement in detail to specify the
analytic inputs. Take fixed small constants
$\eta,\theta,\delta>0$ in that order, each sufficiently small after
the preceding ones, and $z=P^\theta$. We use primes in $(P,2P]$ of
the form
$$
 p=1+2jrs,\qquad J\le j\le 2J,\quad J=\lceil L^3\rceil,\quad
 j\mid\Lambda=\operatorname{lcm}(1,\ldots,\lfloor L^2\rfloor).
$$
There are sets of rows $r\in[R,2R)$ and columns $s\in[S,2S)$, of
sizes $\asymp_\theta R/L,S/L$ respectively, and at least a fixed
positive proportion of the pairs have such a prime. Use **one** prime
per occupied pair, different across pairs. The requirements are

1. $2p^e\le X$ and $3p^e>1.1X$ for some integer $e\ge1$.
2. $r$ is prime, $N=rs$ is squarefree with all prime factors
   $>z$, and $RS\asymp P/J$.
3. $D_p=\gcd(N,\operatorname{ord}_p(2))>P^{1/2+\delta}$,
   $r\mid D_p$ and $D_p/r>z$.

Both $R,S\ge z/2$. A row is allowed to contain missing entries.

### Counting with one marked factor

Put $K=\log(X/2)$ and take the union of
$$
 I_e=(\exp((K-\log(5/4))/e),\exp(K/e)],\qquad
 5P/4\le \exp(K/e)\le7P/4.
$$
There are $\asymp K/L^2$ disjoint intervals, each of length
$\asymp PL/K$, with total length $W\asymp P/L$. Indeed adjacent
logarithmic upper endpoints differ by $K/(e(e+1))$, larger than
the log widths. These intervals give requirement 1.

Use all $j$ in the displayed range dividing $\Lambda$. There are
$\gg J$ of them. The integers excluded by primes $q>L^2$ number at
most $J(\log(3/2)+o(1))$ by Mertens and $\pi(2J)=o(J)$.
Higher prime powers $q^a>L^2$ up to $2J$ with $a\ge2$ cost $o(J)$
by convergence of their reciprocal sum and $O(\sqrt J\log J)$
rounding errors. In particular $\sum_j1/\varphi(2j)\asymp 1$,
using the bounded average of $j/\varphi(j)$ by divisor expansion.

Here are details of the sieve convention, as in
[#945 §2](https://github.com/porarrirr/yamamura-conjecture/blob/e8db6763b0f1adc659a99559a061c175aec15cbc/research/strategies/signed-band-concentration.md#2-prime-supply).
For an upper or lower bound up to absolute factors on the local
product it suffices to sum errors at squarefree moduli at most
$y^{C_0}$, with coefficients $O(1+\log\log y)$, when sieving to $y$.
We use at most three excluded classes per prime, or prime progression
densities $1/q,1/(q-1)$, always with density strictly below 1 and
the small-prime allowed proportions bounded below. To see the claim,
group primes by $y^{2^{-i-1}}<q\le y^{2^{-i}}$. Use inclusion-exclusion
to even order $2(i+k)$ and odd order $2(i+k)-1$ in each group,
giving bounds $U_i,L_i$. Use $\prod U_i$ above and subtract
$\sum_i(U_i-L_i)\prod_{j\ne i} U_j$ below. The expected difference in
the independent model in each group is at most
$M^{2(i+k)}/(2(i+k))!$ for an absolute $M$, by Mertens. Each group
product is bounded below absolutely. Take $k$ large enough that
the sum of relative errors is below $1/4$ and
$C_0=\sum_{i\ge0}2(i+k)2^{-i}$. On integer intervals each modulus
costs $O(3^{\omega(d)})$ in endpoint errors. We can therefore sieve
to $P^{c_0}$ for a sufficiently small absolute $c_0$ on all intervals
of length at least $P^{0.4}$, with errors negligible even after
logarithmic losses.

Count primes $1+2jN$ in the union, marking a prime
$P^{1/2-2\eta}<v\le P^{1/2-\eta}$ dividing $N$ and requiring
$N$ to be $z$-rough (free of prime factors at most $z$).
Sieve divisors $d$ of $N$ supported up to $z$ using the progression
$1\bmod 2jvd$. The densities relative to $2jv$ are $1/q$ if
$q\mid2j$ and $1/(q-1)$ otherwise. The product is
$\gg1/(\theta L)$ with an absolute constant.

For the progression errors use
[Perelli, Pintz and Salerno, pp. 529–530, (2) and (3)](https://www.numdam.org/article/ASNSP_1984_4_11_4_529_0.pdf)
at $x=2P$, interval exponent $1-\eta/5$, level $1/2-\eta/2$,
strictly below the permitted exponent $1/2-\eta/5$.
Take $C_0\theta<\eta/3$ and $1/C<\eta/10$. Partition the union into
$O(W/x^{1-\eta/5})$ intervals of length at most $x^{1-\eta/5}$,
including remainders. The summed maximum error for von Mangoldt
weights is $O_B(W/L^B)$ for any fixed $B$. Prime powers cost
$O(P^{1-\eta/2}L^2)$ before weights from representations.
The multiplicity of a modulus $a=2jvd$ is at most $\tau(a)^2$.
For $\tau(a)^2\le L^b$ increase the original log saving. On the tail use
$O(PL^2/a)$ trivially for the error and
$\sum_{a\le 2P}\tau(a)^4/a\ll L^{16}$ by Euler product, taking
$b$ large in terms of the desired saving. This absorbs the
truncation coefficients too. Using $\sum_v1/(v-1)\asymp\eta$ and
dividing by $\log p\asymp L$ gives at least
$$
                      c\eta W/(\theta L^2)                         \tag{2}
$$
marked primes for an absolute $c>0$. There are at most two markings
per prime and the small-factor part $2j$ is unique.

### Removing unwanted orders

* Exclude $N$ having a prime $w>P^{1/2-\eta}$. Write $N=vwk$ with
  rough $k\le 2P^{3\eta}$. For fixed $j,v,k$ sieve $w,1+2jvkw$
  for primality up to $P^{c_0}$ on the rescaled intervals, of lengths
  $>P^{0.4}$. The bound is $O(W/(\varphi(2jvk)L^2))$ because primes
  dividing the coefficient remove only one class. As
  $\sum_k1/\varphi(k)\ll 1+\eta/\theta$ by the Euler product over
  primes between $z$ and $2P^{3\eta}$, the loss relative to (2) is
  $O(\theta+\eta)$.
* Exclude any divisor $d\mid N$ in
  $[P^{1/2-\delta},P^{1/2+\delta}]$. For each rough $d$ use the
  sieve on $k,1+2jdk$ up to $z$, where $N=dk$. This costs
  $O(W/(\varphi(2jd)\theta^2 L^2))$. Each dyadic range $[T,2T]$
  of such $d$ contains $O(T/(\theta L))$ rough integers, and
  $d/\varphi(d)\le 2$ for $P$ sufficiently large. Thus
  $\sum_d1/\varphi(d)\ll\delta/\theta$ and the relative loss is
  $O(\delta/(\eta\theta^2))$, allowing both markings.
* Repeated prime factors in $N$ cost $O(P^{1-\theta})$ by summing
  $2P/i^2$ for $i>z$. Primes with $\operatorname{ord}_p(2)\le
  P^{1/2-\delta/2}$ divide $\prod_{i\le P^{1/2-\delta/2}}(2^i-1)$
  and cost $O(P^{1-\delta})$ by size.

Choose the constants in the stated order with $\theta<c_0$ and
$\delta<\theta$. A positive proportion remains. The order supported
on $N$ is at least $\operatorname{ord}_p(2)/(2j)>P^{1/2-\delta}$
and is a divisor of $N$, hence bigger than $P^{1/2+\delta}$. Every
prime factor is at most $P^{1/2-\eta}$. Choose $r$ the least prime
factor of $D_p$ and $s=N/r$. This proves requirements 2 and 3.

### From primes to distinct pairs

Let $w(N)$ count remaining choices of $j$. We claim
$$
             \sum_N w(N)(w(N)-1)\ll_\theta PJ/L^5 .             \tag{3}
$$
For distinct $j,k$ first restrict real $N$ by membership of both
$1+2jN,1+2kN$ in the union of the $I_e$. The intersection has
$O(K/L^2)$ components by counting endpoints, and total length
$O(P/(JL^2))$. To see the last saving write $t=\log(1+2jN)$ and
$a=\log(k/j)$, with $1/(2J)\ll |a|\le\log 2$. Up to absolute
constant factors the restrictions imply
$$
 \|K/t\|\ll 1/L,\qquad \|K/(t+a)-K/t\|\ll 1/L ,
$$
where $\|\cdot\|$ is distance to the nearest integer. Replacing
$\log(1+2kN)$ by $t+a$ changes its argument by $O(1/P)$, harmless
since $K\asymp P^{1/C}$. The derivative of the second phase has
constant sign and magnitude $\asymp K|a|/L^3$ tending to infinity.
Its allowed set on a bounded interval in $t$ has length $O(1/L)$
and $O(1+K/L^3)$ components. On a component of length $v$ the
first restriction costs $O(v/L+L/K)$ by monotonicity and derivative
size $\asymp K/L^2$. Sum and use $dN/dt\ll P/J$.

Enlarge components of length less than $P^{0.8}$ to that length.
The total length is still $O(P/(JL^2))$. Sieve $N,1+2jN,1+2kN$
to $z$. Three classes are forbidden except at primes dividing
$6jk(j-k)$ where we may keep just the zero class. Thus the number
for this pair is
$$
   \ll_\theta \frac{P}{JL^5} F(j)F(k)F(|j-k|),\qquad
   F(a)=\prod_{q\mid a,\ q\ {\rm prime}}(1+10/q).
$$
The third moment of $F$ up to $2J$ is $O(J)$ by expansion, since
$\prod_q(1+((1+10/q)^3-1)/q)$ converges. Hölder over ordered
pairs gives (3), using the $O(J)$ multiplicity of each positive
difference.

Now $\sum w\gg P/L^3$. Cauchy–Schwarz gives $\gg P/(JL)$
different $N$ (use $\sum w^2=\sum w+\sum w(w-1)$). Keep one
prime per $N$. There are $O(L)$ dyadic pairs $(R,S)$ because
$RS\asymp P/J$. One pair contains $\gg P/(JL^2)$ occupied cells.
Use all primes in the row bin and all squarefree rough integers
in the column bin. Their numbers are $O_\theta(R/L),O_\theta(S/L)$
by the prime number theorem and the upper sieve to
$\min(z,S^{1/(4C_0)})$. Both lower bounds and a positive table
density follow from the occupied count. The selected primes form
a set $\mathcal P$ with $|\mathcal P|\gg P/L^5$. Only this one table
is used below.

## 3. A mixed sign and its four corners

For a nonempty subset $B$ of the allowed slopes write
$$
       f_p(t)=\prod_{b\in B}\chi_p(3(1+2^{bt})).
$$
Here $\chi_p$ is the quadratic character with $\chi_p(0)=0$.
For any fixed signs $\sigma_p$ and fixed $\epsilon>0$, we prove
$$
 \#\{1\le t\le2X:\ |\sum_{p\in\mathcal P}\sigma_p f_p(t)|
                         \ge\epsilon|\mathcal P|\}
        \le \exp(O_{A,\epsilon}(L^2)).                         \tag{4}
$$
The constant is uniform in $B$ and the signs. In particular the
exceptional set may depend on them. A zero at any slope implies
$r\mid t$ because $r\mid\operatorname{ord}_p(2)$ and $r>2H$.
There are $O(\log X)$ such possible rows, which is $o(R/L)$.
Thus the union of all zero cells for each $t$ is negligible.

Freeze $t\bmod 2\Lambda$. The number of possibilities is
$\exp(O(L^2))$ by Chebyshev's estimate. At a cell with prime
$p=1+2jrs$, use the CRT idempotents modulo $2j,r,s$ to express
$$
             2^t=a u_1^x u_2^y,\qquad
             x=t\bmod r,\quad y=t\bmod s .
$$
The factor $a$ is fixed and nonzero. The orders of $u_1,u_2$ are
$r,D_p/r$, coprime. Let $g_{rs}(x,y)$ be the resulting signed
function $\sigma_p f_p(t)$ or zero for an empty cell.

For independent uniform $x,x'\bmod r$ and $y,y'\bmod s$,
$$
 0\le {\mathbb E}\,g(x,y)g(x',y)g(x,y')g(x',y')
       \ll 1/r+r/D_p + H^2\sqrt p/D_p\ll P^{-\delta/2}.         \tag{5}
$$
The average is a mean of squares. The ratios $U=u_1^{x'-x}$ and
$V=u_2^{y'-y}$ are independent of each other and of the uniform
base point $u_1^x u_2^y$ in the subgroup of order $D_p$. The first
two error terms cover $U=1$ or $V=1$. Otherwise $W=\{1,U,V,UV\}$
has four distinct elements and every nonidentity order has all
prime factors $>z$. Take $C$ so large that $H<z/2$ and
$H^2\le P^{\delta/2}$. Pull the base point back by the power
$J_0=(p-1)/D_p$ on $\mathbb F_p^\times$. The polynomial to test is
$$
             \prod_{b\in B,\ w\in W}
                       (1+(aw)^b Z^{J_0 b}).                   \tag{6}
$$
The signs and the factors of 3 have fourth powers and disappear.

**Why (6) is not a constant times a square.** Let $M=\max B$.
Take a primitive $2M$-th root $\zeta$ in the algebraic closure
and choose $\xi$ with $a\xi^{J_0}=\zeta$. It is a simple zero of
the factor $(M,1)$ since $p\nmid J_0 M$. For a second factor to
vanish there one needs $(w\zeta)^b=-1$. Raising to $2M$ gives
$w^{2Mb}=1$, so $w=1$ by the order restriction. Then $M\mid b$
and $b=M$. This isolates a single simple zero even for nested slopes
such as $1,3,9$ where whole sets of other roots can be shared.
The Lean declaration `ScaledDivisorSigns.nonsquare` proves this
over any algebraically closed field with the two characteristic
restrictions and $w^{2Mb}\ne1$ for nonidentity $w$.

The [Weil bound for polynomial character sums](https://arxiv.org/pdf/1404.1677#page=12)
now gives (5), since the degree is $4J_0\sum b\ll J_0 H^2$ and
removing zero costs at most one in the unnormalized sum. This uses
the joint order even if neither factor separately exceeds $\sqrt p$.

## 4. Recovering a short list on one side of the table

We include the argument to make precise which input is varied.
Let $\alpha=\delta/16$. For each $T\subseteq\mathbb Z/s$ with
$|T|>sP^{-\alpha}$, expand the square below and apply
Cauchy–Schwarz over $T^2$, then enlarge the sum of squares to the
whole column-residue space. By (5),
$$
 \mathbb E_x\left(\mathbb E_{y\in T}g_{rs}(x,y)\right)^2
       \ll (s/|T|)P^{-\delta/4} \ll P^{-3\delta/16}.             \tag{7}
$$

Write $\mathcal U,\mathcal V$ for the row and column bins. If (4)'s
bias occurs, after a possible global change of sign,
$\mathbb E_s F_s(y_s)\ge8\gamma$ for a fixed $\gamma>0$ by table
density, where $x_r=t\bmod r$, $y_s=t\bmod s$ and
$F_s(y)=\mathbb E_r g_{rs}(x_r,y)$. Sample $O_\gamma(L)$ rows
uniformly with replacement. With positive probability the sample
averages $G_s(y)$ differ by at most $\gamma$ from $F_s(y)$
simultaneously at all $O(P^2)$ locations $(s,y)$, by the bounded
independent sample tail inequality and a union bound. Only the sampled
rows and their residues, the frozen residue and the global sign are
recorded. This costs $\exp(O_\gamma(L^2))$ descriptions.

Set $T_s=\{y:G_s(y)\ge3\gamma\}$, long if $|T_s|>sP^{-\alpha}$.
At least $4\gamma|\mathcal V|$ actual entries have $F_s(y_s)\ge4\gamma$
since $F_s\le1$. Either at least $2\gamma|\mathcal V|$ short lists
contain $y_s$, or at least that many lists are long. In the latter
case $F_s(y)\ge2\gamma$ throughout every long list. Hence at least
$\gamma|\mathcal U|$ rows have
$$
    \mathbb E_{s\ {\rm long}}\mathbb E_{y\in T_s} g_{rs}(x_r,y)
                      \ge\gamma .
$$
On each row at most $O_\gamma(rP^{-3\delta/16})$ residues meet this
last test by Jensen and (7). These tests are defined by the
description alone. Thus on one side of the table a fixed positive
fraction of the lists are hit, each of size $\ll_\gamma ZP^{-\alpha}$
for $Z=R$ or $S$. On the column side empty out the long lists when
using the first alternative.

The $N_0\asymp_\theta Z/L$ moduli are distinct and squarefree,
each with at most $k_0=\lceil2/\theta\rceil$ prime factors. A nonzero
difference of two inputs has at most $O(\log X)$ different prime
factors. At most $O_\theta((\log X)^{k_0})$ of the moduli divide it.
For $T$ distinct inputs in the same description and alternative, sum
the squared occupancies at the listed residues. The lower bound
comes from Cauchy–Schwarz on the total hits and the upper bound from
counting pairs. This gives
$$
 \frac{c_\gamma T^2N_0}{ZP^{-\alpha}}
 \le TN_0 + O_\theta(T^2(\log X)^{k_0}).
$$
Choose $C\alpha>2k_0$ as well. Then $T\ll_{\gamma,\theta} ZP^{-\alpha}$,
which proves (4) after summing over descriptions. None of the
sampling assumes independence between primes.

## 5. Actual conductor products, deletion and fixed cosets

If $p\in\mathcal P$, only terms of degrees $p^e,2p^e$ survive
in $A_n\bmod p$ and $c_n=L_n/(2p^e)$ is a unit for
$L_n=\operatorname{lcm}(1,\ldots,n)$. Monicity of
$1+Z+\cdots+Z^{s-1}$ permits the drop in the second degree of the
resultant. Evaluating at $0,-2$ and using Frobenius gives
$$
                   V_s(n)\equiv c_n^{s-1}(2^s+1)/3\bmod p .    \tag{8}
$$
This includes $p\mid s$. The character is independent of $n\in I$.
At every prime $3X/4<l<9X/10$ only the monomial of degree $l$
survives. Every odd $R_d(n)$ with $d>1$ (odd index) is a square unit
there since $\Phi_d(0)=1$ and $\varphi(d)$ is even. The resultants
are therefore nonzero and positive by conjugate pairing.
The first-band observation holds also for arbitrary products of them.

Here is a uniform version of the argument for small twists.
Fix any positive rational squareclass $c$, a subset $S$ of the odd
indices in $(1,h]$ and a nonempty $B\subseteq\mathcal B$. Consider
solutions, allowing the indicated degrees to vary in $I$, of
$$
 \left[\prod_{b\in B}V_{bt}(n_b)\prod_{d\in S}R_d(n_0)\right]
                    =[c e],\qquad 1\le e\le X^{K_1 u},          \tag{9}
$$
where $e$ is a squarefree integer and brackets here mean rational
squareclasses. Take $K_1$ fixed. The following bounds are uniform
even in $c$.

If solutions exist, fix one $e_0$. For any other solution the
squarefree part $a$ of $e e_0$ gives a primitive quadratic character
of conductor $\le Q=4X^{2K_1u}$ which is $+1$ throughout the common
first band just specified. Indeed the ratio of the two integral
products is a square unit there. Distinct $a$ give distinct
primitive characters, including the trivial one. The map $e\mapsto a$
is injective. Let $k=\lceil2\log Q/\log X\rceil$, and use coefficients
counting ordered products of $k$ primes in that band. Writing $M_1$
for its prime count, the sum of squares of the coefficients is
at most $k!M_1^k$ by unique factorization. Each character has sum
$M_1^k$ against the coefficients. Thus the
[multiplicative large sieve](https://kskedlaya.org/ant/chap-largesieve2.html)
and the prime number theorem bound the number of possible $e$ by
$$
  (X^k+Q^2)k!/M_1^k\le 2k!(O(\log X))^k=\exp(O_{K_1}(u^2)).
$$

Fix one of these $e$. On removing from $\mathcal P$ the primes
dividing $\prod_{1\le i\le h}(2^i+1)$, all the low-column signs
are fixed by (8) and triangular inversion. This removes $O(h^2)$
primes. Take the positive squarefree integer $d_*$ representing
$[ce]$. At the remaining primes use the product of the low signs
times $(d_*/p)$ for $\sigma_p$, assigning an arbitrary sign at
omitted primes and at divisors of $d_*$. Whenever all moving
values are units at a remaining prime, (9) implies $p\nmid d_*$
and $\sigma_p f_p(t)=1$. Every solution therefore satisfies (4)'s
bias inequality with $\epsilon=1/2$ for large $X$, since moving
zeros occupy $o(|\mathcal P|)$ positions. This deals even with
unbounded representatives of the prescribed coset.

Take a union over $S$, $B$ and $e$. The first two choices cost at
most $2^{2h}$. For the version uniform over lists of length $\le u$,
the number of distinct nonempty subsets $B$ to test is at most
$(1+\lfloor H\rfloor)^{\lfloor u\rfloor}=\exp(O_A(u^2))$.
Taking $c=1$ proves independence, since a relation after deletion
would make the product have a squarefree part supported on the
deleted primes. Chebyshev's estimate puts that part below
$X^{K_1 u}$ with $K_1$ large enough. More generally this works
for every deleted set of bounded total log weight as in §1.
Taking $B=\{1\}$ and any representative $c$ of the specified coset
gives the fibre bound in (1). No selection of a sign vector after
seeing $t$ is allowed except for the explicitly counted choices.

## 6. Verification and scope

Run the following from the repository root with Lean and Mathlib
v4.36.0 and Python 3.12.16.

~~~sh
lake build Yamamura.Research.ScaledDivisorSigns
lake env leanchecker --verbose Yamamura.Research.ScaledDivisorSigns
python3 Yamamura/Research/check_scaled_divisor_signs.py
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/scaled.json
~~~

* The Lean declaration checks (6) for general finite sets $B,W$ with
  the hypotheses in §3. The module imports the polynomial derivative,
  roots of unity over algebraically closed fields, algebraic closedness,
  finite products and the ring tactic. The local module build took
  8.37 s including Lake startup, with peak child RSS 1,483,884 KiB.
  The prime supply, Weil estimate, concentration and rank deductions
  are paper arguments.
* The [finite check](../../Yamamura/Research/check_scaled_divisor_signs.py)
  uses all $10003\le p<12000$ prime with $p\equiv3\bmod4$,
  $(p-1)/2=rs$ for primes $11\le r<s$ and both coordinates active
  in the order of 2. Across 18 primes and all 15 nonempty subsets
  of $1,3,5,9$, the grid and direct exponent calculation agree on
  1,500,390 entries, including 150 zeros. It also checks the
  four-corner bound with the actual sum of slopes.
* At $m=14\,549\,535=3^2\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19$
  and $n=m^2=211\,688\,968\,716\,225$ in the strict third quarter,
  take the first 3,644 primes $p\equiv7\bmod8$ in
  $(\sqrt{n/3},\sqrt{n/2}]$, ending at $8\,630\,239$.
  The order of 2 is odd, so (8) gives only units. The sign matrix
  on **all** 3,644 columns $V_s(n)$ for $1<s\mid n$ has binary
  rank 3,644. Triangular inversion gives independence of all
  actual $R_d(n)$. The last column has 1,813 negatives, so this
  example is detected by the second band. This finite calculation
  uses no asymptotic threshold. It is a Python certificate, outside
  the Lean audit.

For a prescribed residual $m$, proving $[V_{m^2}(m^2)]\ne 1$
in the rational squareclass group remains open.
