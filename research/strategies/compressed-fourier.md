# Counting all small order products at odd squares by short frequencies

Mathematical research for [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
[Lean statements](../../Yamamura/Research/CompressedFourier.lean) ·
[Integer controls](../../Yamamura/Research/check_compressed_fourier.py).

For the larger cofactor range at the actual conductor, see [§7](#7-enlarging-the-conductor-range-by-keeping-the-order-at-the-actual-conductor).

## 1. Result and comparison

Let $m>1$ be odd, $n=m^2$, $1\le Y\le m$ and write $F(x)=\operatorname{ord}_n(x)$
for a unit. Count **positive integers**, including composite numbers, by

$$
 N(m,Y)=\#\{x\ge1:(x,m)=1,\ xF(x)\le nY\}.
$$

**Paper claim.** For fixed $k\ge2$ and $\omega(m)\le k$, put
$\theta_k=1/(2^k-1)$. Uniformly in $Y$,

$$
 N(m,Y)\le m^{o(1)}
 \begin{cases}
 m^{2/3}Y + m^{5/6}Y^{1/6} & k=2,\\
 m^{1-\theta_k}Y & k\ge3.
 \end{cases}                                                    \tag{1}
$$

Without a bound on $\omega(m)$ the proof gives
$N(m,Y)\le m^{o(1)}(m^{1-\theta_{\omega(m)}}Y+m^{7/8})$.
No zero hypothesis is used. The $o(1)$ can absorb constants, divisor
bounds and powers of logarithms. These assertions are asymptotic.

In particular (1) bounds, up to $\omega(m)$, the number of primes in the union

$$
 \{p\le n:\ p\mid R_d(n)\text{ for some }1<d\mid n,\ n/d\le Y\}
 \ \cup\ \{p\nmid m:\ pF(p)\le nY\},                               \tag{2}
$$

where $R_d(n)=\operatorname{Res}(\Phi_d,L_n F_n)$,
$L_n=\operatorname{lcm}(1,\ldots,n)$ and $F_n=1+\sum_{i=1}^n X^i/i$.
This counts **even valuations too**. For fixed $0\le\beta<\theta_k$ and
$Y=m^\beta$, this is a power saving against $m$.

* [#998 §2a](https://github.com/porarrirr/yamamura-conjecture/blob/6cd241a80c37e0ab42f026aa48ebc5eeff568b1b/research/strategies/lifted-order-sieve.md)
  already supplies the full range $\beta<\theta_k$ for primes, with an
  unspecified absolute power saving in the error. We reuse its local
  partition and main-term inequality. Here we give explicit exponents
  by retaining subgroups inside the Heilbronn groups and counting
  frequency tuples. We do not need Bourgain's bound or a prime sieve.
* For $Y=1$, the unconditional exponents $32/33,54/55$ in
  [#1000 §4](https://github.com/porarrirr/yamamura-conjecture/blob/82fdc71cd1057002413693d386417df299f28d44/research/strategies/upper-square-root-energy.md)
  for two and three primes become $5/6,6/7$. For prime bases the separate
  [#989](https://github.com/porarrirr/yamamura-conjecture/blob/6389b490f0ccb1ad2c4b0482ca1ae0813c1b7afa/research/strategies/upper-projective-triples.md)
  is stronger on its prime support problem. The useful new range here
  concerns composite roots. We do not treat the union over varying degrees of #1000.

To see (2), discard $p\mid m$. For $p\le n$ choose $p^e\le n<p^{e+1}$.
The only surviving terms modulo $p$ have index divisible by $p^e$.
Up to a nonzero scalar and Frobenius the surviving polynomial is
$\sum_{i=1}^{\lfloor n/p^e\rfloor}X^i/i$.
A common root with $\Phi_d$ is a primitive $d$-th root since $p\nmid d$.
Removing the factor $X$ shows $\operatorname{ord}_d(p)<n/p$.
The kernel of reduction of units modulo $n$ to units modulo $d$ has at
most $n/d$ elements, proving $pF(p)<nY$.

## 2. Local partition

Write $m=\prod_{i=1}^s r_i^{a_i}$ in increasing prime order.
For each $x$ record $f_i=\operatorname{ord}_{r_i}(x)$ and the largest
$j_i\le 2a_i$ with $x^{f_i}=1\bmod r_i^{j_i}$. Put

$$
 B_i=r_i^{2a_i-j_i},\quad B=\prod B_i,\quad Q=n/B,\quad
 t=\operatorname{lcm}_i(f_i B_i)/B,\qquad H=\prod f_i.
$$

The order at $r_i^{2a_i}$ is $f_i B_i$ by lifting the exponent at
odd primes, so $F(x)=Bt$ and $t$ is integral since the $B_i$ are
pairwise coprime. Each class lies in $1\le x\le QY/t$, in the subgroup
$U$ modulo $Q$ of order $H$ cut out locally by $x^{f_i}=1$.
The derivative is a unit at every root and the number of roots modulo
$r_i$ is $f_i$. Dropping the exactness conditions gives an upper bound.
There are at most $\prod_i 2a_i\tau(r_i-1)=m^{o(1)}$ classes, also for
unbounded $s$, by $\tau(v)\ll_\epsilon v^\epsilon$ and $s=o(\log m)$.

We recall the main-term inequality from #998. For $P_i=\prod_{u\le i}r_u^{a_u}$
and $P_0=1$, $f_i$ divides $t\prod_{u<i} B_u$ since its prime factors
are below $r_i$. Since $f_u B_u\le r_u^{2a_u}$, multiplying by the
preceding $f_u$ and bounding the tail by $m/P_i$ gives
$P_i H\le tm P_{i-1}^2$. Iteration gives
$m\le (tm/H)^{2^s-1}$, hence $H/t\le m^{1-\theta_s}$.
If $Y\ge t$ count at most $2HY/t$ by complete periods.
Otherwise put $Z=t/Y>1$. We need the count up to $Q/Z$.

## 3. Subgroup energy

For $S$ in a finite ring put $r_S(b)=\#\{(x,y)\in S^2:x-y=b\}$
and $E_j(S)=\sum_b r_S(b)^j$. For multiplicative subgroups $S\subseteq T$
of the units,

$$
 |T| E_2(S)^2\le |S|^3 E_3(T).                                      \tag{3}
$$

Indeed $E_{j+1}(S)=|S|\sum_{x\in S}r_S(x-1)^j$ by dividing both
coordinates of a pair by the second one. Apply Cauchy–Schwarz for $j=1$,
then enlarge both the counts and the summation set to $T$ and use $j=2$.
These are the Lean declarations `reps_scale`, `moment`, `energy`.

Let $V$ be the product of primes with $j_i=2$ and let $A$ be the
order of the corresponding projection of $U$. Write $R=m/V$.
For $W\mid V$, let $S$ be the projection to $W^2$ of order $A_W$.
It lies in the product $T$ of the full $(r-1)$-st roots modulo $r^2$,
$r\mid W$. We use [Shkredov, *On Heilbronn's exponential sum*, Corollary 7](https://arxiv.org/pdf/1208.6124#page=5),
$E_3(T_r)\ll r^3\log r$ for each local group. Its group of nonzero
$r$-th powers equals the $(r-1)$-st roots by cyclicity.
The third moment multiplies under CRT, so $E_3(T)\le W^3m^{o(1)}$
and $|T|=\varphi(W)\ge W m^{-o(1)}$. In particular (3) gives
$E_2(S)\le A_W^{3/2}Wm^{o(1)}$.

Write $\widehat S(h)=\sum_{x\in S}\exp(2\pi i hx/W^2)$.
The fourth moment over all frequencies is $W^2 E_2(S)$ by orthogonality.
On unit frequencies the transform is constant on each multiplicative
coset of $S$, of size $A_W$. Consequently

$$
 \sum_{\text{unit cosets }C}|\widehat S(C)|^4
 \le m^{o(1)} W^3 A_W^{1/2}.                                      \tag{4}
$$

Use the convention of a single trivial factor when $W=1$.

## 4. Products of frequencies

For fixed $k=2$ or $3$ take $l=2k$. Suppose $1\le b\le X\le 2Q$
are unit frequencies modulo $W^2$ lying in a single coset $C$ of $S$.
If there are $J$ such integers, their ordered $l$-fold products lie
in $C^l$ (the coset of the $l$-th power of a representative).
There are at most $A_W(1+\lfloor X^l/W^2\rfloor)$ possible integer
products. Every product has at most $m^{o(1)}$ ordered representations
by the divisor bound, since $l$ is fixed. Thus

$$
 J\le m^{o(1)} A_W^{1/l}(1+X/W^{1/k}).                            \tag{5}
$$

The finite implications `frequency_count` and `wrapped` encode each
tuple by the residue **and the quotient**. The multiplicity assumption
is only about equal integers. Equations (4) and (5) and Hölder bound
the sum of $|\widehat S(cb)|$ over any such interval of unit frequencies
(with **all** cosets allowed), for any unit $c$, by

$$
 m^{o(1)} X W^{3/4} A_W^{1/8}
 \min\left(1,\left[A_W^{1/l}(1/X+1/W^{1/k})\right]^{1/4}\right).      \tag{6}
$$

Indeed the fourth-power sum is at most the largest coset occupancy
times (4), and the occupancy is also at most $X$. Multiplication by
$c$ permutes the cosets.

### Nonunit frequencies and other local factors

For $1\le h\le D\le Q$ partition by $v=\gcd(h,V)$ and $w=\gcd(h,P)$,
where $P$ is the product of primes with $j_i=1$. Write $h=vw b$,
$W=V/v$, $X=D/(vw)$, omitting empty blocks. The projection to $W^2$
uses (6), since the CRT multiplier times $vw$ is invertible there.
The omitted primes of $V$ cost at most $v$. At primes in $P/w$
the local sum has absolute value at most $\sqrt r$ by expanding the
subgroup indicator as an average of multiplicative characters and
using the Gauss sum formula (the principal sum is $-1$). At primes
of $w$ use $r$ instead. For $j_i\ge3$ use $r_i\le r_i^{a_i/2}$.
Thus everything outside $V$ costs at most $\sqrt{Rw}$.
There are $m^{o(1)}$ pairs $v,w$. In (6) use $A_W\le A$ and
$1/X+1/W^{1/k}\le vw(1/D+1/V^{1/k})$.
The net factor from the bad primes in the refined estimate is at most
$v\sqrt w\,(vw)^{-1}v^{-3/4}(vw)^{1/4}=v^{-1/2}w^{-1/4}\le1$.
For the trivial occupancy estimate it is even smaller. Therefore

$$
 \frac1D\sum_{h=1}^D|\widehat U(h)|
 \le m^{o(1)} R^{1/2} V^{3/4} A^{1/8}
 \min\left(1,\left[A^{1/(2k)}(1/D+1/V^{1/k})\right]^{1/4}\right).  \tag{7}
$$

Here $\widehat U$ uses modulus $Q$. The first option alone uses only
(4), so holds for arbitrary $s$.

### Interval completion

Fourier inversion for $[1,\lfloor Q/Z\rfloor]$ gives a main term
at most $H/Z$. For each nonzero frequency represented with
$|h|\le Q/2$, the normalized geometric sum is bounded by
$\min(1/Z,1/|h|)$. Apply (7) on positive dyadic blocks
$D/2<h\le D$ and use conjugation for negative frequencies.
For $D<Z$, the factor $D/Z$ absorbs $(Z/D)^{1/4}$. Summing costs
only $m^{o(1)}$. Hence the error is bounded by $m^{o(1)}$ times

$$
 E=R^{1/2}V^{3/4}A^{1/8}
 \min\{1,A^{1/(8k)} Z_*^{-1/4}\},\qquad Z_*=\min(Z,V^{1/k}).         \tag{8}
$$

In general the first option gives $m^{7/8}$, proving the claimed
uniform error. In particular for $k\ge4$ this suffices in (1).

## 5. Interpolation and the remaining arithmetic

For $s\le k=2,3$, each $f_i$ contributing to $A$ divides $tB$ and
$B\le R^2$ since $V^2\mid Q$. Hence $A\le(tR^2)^k$.
Also $A\le V$, so $Z_*\ge A^{1/k}/(R^2Y)$. The two bounds in (8)
give

$$
 E\le R^{1/2}V^{7/8},\qquad
 E\le R V^{7/8-1/(8k)}Y^{1/4}.
$$

Raise the second bound to the power $3k/(4k+1)$ and the first to
the complementary power. The result is $m^{5/6}Y^{1/6}$ for $k=2$
and $m^{11/13}Y^{9/52}$ for $k=3$. The latter is at most
$m^{6/7}Y$. The Lean declarations `interpolate` and `interpolate_three`
use the logarithms of $V,R,A,Z_*,Y,E$, respectively. Adding the
main terms over the classes proves (1).

For fixed $k$ and $\beta<\theta_k$ the logarithmic weight of (2)
is $o(m)$, since every prime counted is at most $m^3$.
If the product of the remaining lower conductors $d>1$ with
$n/d>m^\beta$ has odd valuations through $n$ of weight at least
$c m$ for any fixed $c>0$, then for sufficiently large $m$ some
such valuation survives the upper conductors. That gives a nonsquare
discriminant by the [full conductor product](../../Yamamura/Research/TruncatedLogConductorProduct.lean).
The same argument applies if the number exceeds the upper bound,
regardless of weights. We have no such lower bound. The conditional
first-band estimate in
[#982 §5](https://github.com/porarrirr/yamamura-conjecture/blob/1b4ea3251e5e0e25044f9a55ff6aa57c7a1a4d66/research/strategies/top-odd-order.md)
is for **all** primes of a nonsquare product, so does not supply the
required lower bound through $n$. Odd valuations above $n$ may still
match. Establishing a parity mismatch at a specified residual root
remains open.

The local partition, external moment estimate, Fourier analysis,
asymptotics and passage to resultants are paper arguments.
No zero hypothesis or other assumption is added to Lean.

### Refinement for two prime factors

One can lower $5/6$ in (1) to $13/16$ if the error term is written
$m^{13/16}Y^{1/4}$. This refinement is on paper. In (7)–(8) replace
$R^{1/2}$ by

$$
 D_0=\prod_{j_i=1} r_i^{1/2} \prod_{j_i\ge3} r_i .
$$

That is the actual cost before the last simplification of the local
bounds. Crucially $D_0 B^{1/4}\le R^{3/4}$. Check this prime by prime.
For $j_i=1$ the exponent is $a_i/2+1/4\le3a_i/4$.
For $j_i\ge3$ it is at most $a_i/2+1/4$ as well.
For $j_i=2$ it is $(a_i-1)/2$ while $R$ contains $r_i^{a_i-1}$.
Since $Z_*\ge A^{1/k}/(BY)$, the second alternative of (8) now gives

$$
 E_{\rm refined}\le
 D_0 B^{1/4} V^{3/4} A^{1/8-1/(8k)}Y^{1/4}
 \le m^{7/8-1/(8k)}Y^{1/4}.
$$

At $k=2$ use the smaller of this and (1). For $Y=m^\beta$, $\beta\ge1/4$
would favor the older error term, but then the main term already dominates.
At $k=3$ the main term also dominates the refined error.

## 6. Reproduction

Lean and Mathlib 4.36.0. The checks use CPython 3.12.16 and the standard library.

~~~sh
lake exe cache get
lake build Yamamura.Research.CompressedFourier Yamamura.Research.ConductorLoss
python3 Yamamura/Research/check_compressed_fourier.py
python3 -m unittest discover -s tests
python3 scripts/generate_status.py
python3 scripts/verify.py --report .lake/fourier.json
~~~

For every odd $3\le m\le105$ and every unit representative $1\le x\le m^2$,
the script compares the local formula $Bt$ to the order computed by
successively reducing Euler's exponent. It checks the main-term inequality,
the constraints on $A,B,V$, and the two interval descriptions for
$Y=1,2,m$. This covers 158,892 representatives and 476,676 interval tests.
For $V=3,5,7,11,13,15,17,21,33,35,105$ it checks (3) for all products
of local subgroups, 82 comparisons. Omitting 105 for the tuple test, for
each such product it enumerates the cosets hit through $4,10,16$ with
tuple lengths four and six. Of 2,456 blocks, 1,627 include products at
least $V^2$ and 166 have multiple hits. It checks the residue, quotient
and integer multiplicity inequalities. No finite sample is used to infer
the asymptotic constants or the existence of a residual root.

## 7. Enlarging the conductor range by keeping the order at the actual conductor

The replacement of $\operatorname{ord}_d$ by $\operatorname{ord}_n$ in §1
loses information. Here is a separate application of §§2–4 that avoids it.
For fixed $k\ge2$, put $K=2^{k-1}$, $\theta=1/(2K-1)$. Suppose
$\omega(m)\le k$, $1\le Y\le m^{1/K}$, $1\le C\le m$.
Count the union of **all positive integers** $x$ for which some
$1<d\mid n$ satisfies

$$
 n/d\le Y,\qquad (x,d)=1,\qquad x\operatorname{ord}_d(x)\le Cn.
$$

Then the count is at most

$$
 m^{o(1)}\left(Cm^{1-\theta}Y^{K\theta}+m^{7/8}\right).                 \tag{9}
$$

In particular, with $C=1$ this bounds the number of primes up to the degree in
(2) coming from resultants, after adding at most $\omega(m)$ primes dividing
$m$. For $Y=m^\beta$ the saving is a fixed power for
$\beta<1/2^{k-1}$, in place of $1/(2^k-1)$. For $k=2,3,4$ the new
upper thresholds are $1/2,1/4,1/8$. For $C>1$ one can also exclude
primes above the degree with small order at **any** of these conductors
from a set of logarithmic weight $\gg m$, provided
$C\le m^\gamma$ with $\gamma<\theta(1-K\beta)$.
No assertion that such a set must exist is needed in (9).

**Proof.** First take $s=\omega(m)$ and $K'=2^{s-1}$. Set
$D=n/d$, $e_i=v_{r_i}(d)$, $D_i=r_i^{2a_i-e_i}$. In §2 take
$j_i$ only up to $e_i$ and set $B_i=r_i^{e_i-j_i}$. For $e_i=0$
use $j_i=0$ and $B_i=f_i=1$. Define $Q=d/B$,
$t=\operatorname{ord}_d(x)/B$, $H=\prod f_i$ as before.
The interval now ends at $QCD/t$. If $CD\ge t$, complete periods
give at most $2CDH/t$ candidates in the class. Otherwise §4 with
$Z=t/(CD)$ gives $CDH/t+m^{7/8+o(1)}$: the trivial occupancy option
of (7) suffices. Missing local coordinates cost one and the estimate
for $j_i\ge3$ still holds. We show

$$
 mD^{K'-1}\le T^{2K'-1},\qquad T=tJ,\quad J=m/H.                     \tag{10}
$$

Write $W_i=J\prod_{u\le i}(f_u/D_u)$, so $W_s=m/D$.
For $i\ge2$ we have
$$
 f_i\le t\prod_{u<i}B_u\le T W_{i-1}.
$$
Indeed $f_i\mid tB$, and $f_i<r_i$ implies that no prime of
$B_u$ for $u\ge i$ can divide $f_i$. Also
$B_u\le r_u^{2a_u}/(D_u f_u)$ and
$\prod_{u<i}(r_u^{a_u}/f_u)\le J$ because all factors are at least one.
Consequently
$$
 W_1\le T/D_1,\qquad W_i\le T W_{i-1}^2/D_i,\qquad
 D_i>1\ \Longrightarrow\ W_i\le W_{i-1}.
$$
The final implication uses $f_i<r_i\le D_i$.

* If $D=D_1$, iterate $T W_i\le(T W_{i-1})^2$ from
  $T W_1\le T^2/D$. This gives (10).
* Otherwise at least one doubling in the logarithms can be skipped.
  Starting at $T W_1\le T^2$ gives $T m/D\le T^{K'}$.
  Since $K'>1$ and $m\ge D^{K'}$, this forces $T\ge D$.
  Thus $mD^{K'-1}\le T^{K'-1}D^{K'}\le T^{2K'-1}$.

In both cases $CDH/t=CmD/T$ is at most
$Cm(D^{K'}/m)^{1/(2K'-1)}\le Cm(Y^K/m)^\theta$.
There are still only $m^{o(1)}$ choices including $d$, proving (9).
The argument counts all integers and does not assume that reduction
from modulus $n$ to modulus $d$ has a large kernel on the cyclic group
generated by $x$.

[ConductorLoss.lean](../../Yamamura/Research/ConductorLoss.lean)
checks the logarithmic iteration for $u(i)=\log(TW_{i+1})$,
$n_{\rm steps}=s-1$. The local arithmetic producing its hypotheses and
the analytic estimate (9) are paper arguments. In the command of §6 the
additional integer checks use all odd $3\le m\le105$, all $d>1$
dividing $m^2$, and $1\le x\le d$ coprime to $d$. They check the
recurrence on 198,432 inputs and (10) on all 183,984 in range,
including 1,140 with a later skipped step.

### Above the degree and the support of nonsquare products

When the lower cutoff $x>n$ is imposed, a simpler count allows a larger
$C$. For each $d$ put $f=\operatorname{ord}_d(x)$. Then $f<C$ and
$f\mid\varphi(d)$, so $m^{o(1)}$ choices suffice. There are at most
$f^k$ solutions to $u^f=1\bmod d$ by cyclicity at odd prime powers and
CRT. Each residue provides at most $1+CD/f$ integers up to $Cn/f$.
Thus the union above $n$ has size at most $m^{o(1)}YC^k$.

Take $Y=m^\beta$, $C=m^\gamma$ with
$0\le\beta<1/K$ and $0\le\gamma<(1-\beta)/k$. The union of

1. all primes through $n$ dividing any of the $R_d(n)$ with $1<d\mid n$
   and $n/d\le Y$, and
2. all primes above $n$ with $p\operatorname{ord}_d(p)\le Cn$
   for **at least one** such $d$

has total log weight $o(m)$. Indeed use (9) with multiplier **one**
in the first part, and the last paragraph in the second. All primes
in these sets are at most $m^3$.

Only for the following implication, assume the first-band lower bound
of [#982 §5](https://github.com/porarrirr/yamamura-conjecture/blob/1b4ea3251e5e0e25044f9a55ff6aa57c7a1a4d66/research/strategies/top-odd-order.md)
under RH and quadratic Dirichlet GRH. Then **every nonsquare product**
of the selected upper conductors retains odd valuations of total log
weight $\gg m$ at primes $p>n$ with
$p\operatorname{ord}_d(p)>Cn$ simultaneously for **every** selected $d$.
In particular if the full product is a square, the complement of any
such nonsquare product must share all these odd valuations modulo two.
The count alone does not imply that a particular upper product is nonsquare.
