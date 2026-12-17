# Odd valuations for cofactors up to a nearly full logarithm

Research for [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
[Lean order bound](../../Yamamura/Research/OddOrderSelection.lean) ·
[Integer checks](../../Yamamura/Research/check_odd_order_selection.py)

Let $m$ be odd, $n=m^2$, $L=\log m$, $\ell=\log L$, and write
$R_d=\operatorname{Res}(\Phi_d,A_n)$ for $1<d\mid n$, with
$A_n=\operatorname{lcm}(1,\ldots,n)(1+\sum_{j=1}^n X^j/j)$.
Put $D(B)=\{d>1:d\mid n,\ n/d\le B\}$.

**Paper claim.** Uniformly for $1\le B\le L$ as $m\to\infty$,
$$
 \sum_{\substack{p\le n\ \mathrm{prime}\\
        v_p(R_d)\ \mathrm{odd\ for\ some}\ d\in D(B)}}\log p
 \ \le\ m B L^{-1+o(1)}.                                               \tag{1}
$$
There is no restriction on $\omega(m)$ and no zero hypothesis in (1).
In particular the weight is $o(m)$ for $B\le L^{1-\epsilon}$
with any fixed $0<\epsilon<1$.
[PR #982](https://github.com/porarrirr/yamamura-conjecture/blob/1b4ea3251e5e0e25044f9a55ff6aa57c7a1a4d66/research/strategies/top-odd-order.md)
obtains $o(m)$ up to $L^{2/3-\epsilon}$.
We use its Cauchy restriction and large-order argument, and the mixed
modulus sieve of [PR #998 §2a](https://github.com/porarrirr/yamamura-conjecture/blob/6cd241a80c37e0ab42f026aa48ebc5eeff568b1b/research/strategies/lifted-order-sieve.md).
The new step is to charge the primes absent from the conductor according
to whether they are needed to realize a least common multiple.

## 1. One choice for all conductors

Fix a unit $x$ modulo $n$. Write $F_d=\operatorname{ord}_d(x)$,
$F=F_n$, $R=\operatorname{rad}(m)$ and $W=n/R$.
For each $r\mid R$ prime, let $f_r$ be the odd part of $F_r$.
Set $G=\operatorname{lcm}_{r\mid R} f_r$. For each prime power exactly
dividing $G$ (one per prime), take the least $r$ attaining its exponent.
Let $A$ be the set of chosen primes. Thus $|A|\le\omega(G)$ and $A$
depends only on the odd parts. Its local orders already supply $G$.

For **any** $d\mid n$ let $U$ be any set of primes $r\mid R$ with
$r\nmid d$, $r\notin A$ and $F_r\mid 2 f_r$. Then
$$
                    F\prod_{r\in U}r\ \le\ 2 F_d (n/d).                \tag{2}
$$
Indeed let $V$ be the other primes of $R$ absent from $d$. Each chosen
$f_r$ divides $M=F_d\prod_{r\in V}(r-1)$, hence so does $G$.
Consequently the order at $D=d\prod_{r\in U\cup V}r$ divides $2M$.
Projection to $D$ has kernel of size at most $n/D$, giving (2).
The Lean statement `uniform_bound` gives this simultaneously for all $d,U$,
for any positive modulus and any $f_r\mid F_r$. Its choice of a maximizing
index need not break ties by size. The projection proof adapts
[#1000](https://github.com/porarrirr/yamamura-conjecture/blob/82fdc71cd1057002413693d386417df299f28d44/Yamamura/Research/UpperConductorSupport.lean).
The rest of this note is a paper proof.

## 2. A weight on complete residue classes

Discard $p\mid n$ at cost $\le\log n$. Put $x=p\bmod n$. If $p$
contributes via $d$, then $F_d$ is odd by the residue degree divisibility
in [#991 §1](https://github.com/porarrirr/yamamura-conjecture/blob/4328b975a6a5e5f7bdfe06519f1a58c175cc91d9/research/strategies/cyclotomic-valuation-order.md).
Therefore
$$
 E=\{r\mid R:F_r\text{ even}\},\qquad u=\prod_{r\in E}r
 \quad\Longrightarrow\quad u^2\mid n/d,\qquad u\le\sqrt B
$$
where indices $r$ always denote primes. Put $a_r=v_2(r-1)$,
$P=A\cup\{r:a_r>1\}$, and $v=\prod_{r\in E\setminus P}r$.
The primes in this last product meet (2).

Let $g=F_R$, $\gamma=(g,W)$, $t=g/\gamma$, $h=(F,W)$.
The unit group is the product of the units modulo $R$ and a cyclic group
of order $W$. Thus $F=\operatorname{lcm}(g,j)$ for some $j\mid W$,
$\gamma\mid h$ and $F=ht$. By #982 §§1,6, $pF_d<n$ and
$p(F_d/F_{\operatorname{rad}(d)})^2<2n$. To recall the second bound,
put $k=\lfloor n/p^b\rfloor$ with $p^b\le n<p^{b+1}$.
At a primitive $d$-th root the leading reduction gives a zero of
$\sum_{i=1}^k X^i/i$ after removing Frobenius. For
$w=F_d/F_{\operatorname{rad}(d)}$ the $w$-th power of the root lies
in the field of size $p^{F_{\operatorname{rad}(d)}}$ by primewise lifting,
and the extension has degree $w$. Sorting by index modulo $w$ gives
$w$ vanishing rows. If $k=aw+c$, $0\le c<w$, there are $c$ rows
of length $a+1$ and $w-c$ of length $a$. A length $l$ cannot occur
$l$ times, by the Cauchy determinant with denominators in $[1,k]$,
$k<p$. Here $k>F_d\ge w$ by removing the zero root. Hence
$w\le 2a-1$ and $w^2<2k$.

Using $F\le(n/d)F_d$, $F_{\operatorname{rad}(d)}\mid g$ and (2) gives
$$
 p\le \frac nF Y(x),\qquad
 Y(x)={\bf1}_{u\le\sqrt B}\min\{B,\ 2B/v,\ 2B^2g^2/F\}.                \tag{3}
$$
In particular the cutoff is a function of the local orders alone.

For clarity, the sieve in #998 §2a gives for this cutoff
$$
 \sum_{\substack{p\nmid n\\p F(p)\le nY(p)}}\log p
 \ll \frac n{\varphi(n)}\sum_{x\bmod n}^{*}\frac{Y(x)}{F(x)}
        + m^{1-\delta}                                                  \tag{4}
$$
with absolute $\delta>0$. Here and below the star denotes units.
We detail uniformity because replacing the cutoff by its maximum before
summing would lose the improvement.

Partition by the exact orders modulo each $r$ and each $r^{2v_r(m)}$.
There are $m^{o(1)}$ classes by the divisor bound and
$\prod_{r\mid R}(r-1)\le m$ (use $\tau(z)\ll_\eta z^\eta$ locally
and $\omega(m)=o(\log m)$). In each class the interval length
$T=nY/F\le nL$ is fixed. For local order $b_r$ modulo $r$, fix
the largest $j_r\le 2v_r(m)$ at which the order is still $b_r$.
The order then increases by $r$ per step, by LTE. Thus the local
test is for exact order $b_r$ at $r^{j_r}$ minus that at $r^{j_r+1}$
when the latter level exists. Möbius inversion gives $m^{o(1)}$ signed
subgroup tests modulo $Q\mid n$, each subgroup of size $\le\prod b_r\le m$.

For any integer $a$ coprime to $n$, the class count on multiples of $a$
in $[1,T]$ is $\rho T/a+O(m^{1-\delta_0})$ for some absolute $\delta_0>0$,
where $\rho$ is its proportion among all $n$ residues. Indeed for a
subgroup of size at most $m^{1/2}$ the trivial remainder bound suffices.
For larger subgroups use Fourier completion on the dilated interval.
At a nonconstant frequency of conductor $D$ with $Q/D\le m^{1/4}$,
the image subgroup has size $>m^{1/4}\ge D^{1/8}$.
[Bourgain, Remark (2), p. 351](https://www.numdam.org/item/10.1016/j.crma.2007.01.019.pdf#page=3)
bounds the normalized sum by $O(D^{-\tau})$ at the primitive frequency,
for some absolute $\tau>0$. Here $D>m^{1/4}$. The normalized interval
coefficients have absolute sum $O(\log(2Q))$. For $Q/D>m^{1/4}$,
the coefficients of conductor $D$ have absolute sum
$O((D/Q)\log(2D))$ by the geometric series bound, so the trivial
subgroup bound suffices on summing over divisors. Dilation by a unit
preserves the conductors. This proves the claimed uniform error.

Apply the Selberg upper sieve as in #998 §2 to each class with
$z=m^{\delta_0/8}$ and squarefree indices coprime to $n$.
Its denominator is at least $(\varphi(n)/n)\log z$, by grouping
reciprocals by radical and separating the part supported on $n$.
The weights have $|\lambda_a|\le a$, so the summed remainder per class
is $O(z^4m^{1-\delta_0})$. Adding primes through $z$, multiplying by
$O(\log m)$ and summing the main terms $\rho T$ proves (4).

## 3. Averaging the cutoff

Normalize the main term in (4) by $m$. Fix the residue $y$ modulo $R$
and vary the cyclic component $z$ of order dividing $W$.
The order $F$ is $g$ times the order of $z^g$. The latter map has
fibers of size $\gamma$, so each $h\mid W$ divisible by $\gamma$
has $\gamma\varphi(h/\gamma)\le h$ preimages with $F=ht$.
The normalized quantity is therefore at most
$$
 \frac Rm\,\mathbb E_y\sum_{\gamma\mid h\mid W}\frac{Y(y,h)}{t},           \tag{5}
$$
with uniform $y$ among the units modulo $R$.
Let $J=m/R$, $k=\omega(m)$, $e=\sum_{r\mid R}(a_r-1)$.
Decompose $y$ into its odd component $y_o$ and its 2-primary component.
Each 2-primary choice has probability $2^{-k-e}$.
For fixed $E$ at most $2^{\sum_{r\in E}a_r}\le u$ choices occur.
Thus $u\le\sqrt B$ permits at most $O(B)$ choices in total.
All primes in $\gamma$ are odd and $\gamma=(G,W)$ depends only on $y_o$.

Two elementary bounds from #982 §2 are
$$
 J^{-1}2^{-k}\tau(W)\le J^{-1/3},\qquad
 J^{-1}2^{-k}\tau(W/\gamma)\le1/\tau(\gamma).
$$
Indeed for $r^a\parallel m$ and $j=v_r(\gamma)$ use
$a\le r^{2(a-1)/3}$ and $(j+1)(2a-j)\le a(a+1)\le2r^{a-1}$.
We may discard $J>L^{24}$, $2^e>L^8$, $t>L^8$, or
$\tau(\gamma)>L^8$ at cost $O(B^2 L^{-8})$ in (5).
The following details give the intermediate saving needed uniformly
in each remaining 2-primary choice.

**Small $h$.** Put $Z=\exp(L/\ell^2)$. If all $r\mid R$ are $\le Z^4$,
a uniform divisor $h$ of $W$ includes each prime independently with
probability at least $1/2$. By applying Markov to
$\exp(-\sum_{r\mid h}\log r/\log Z)$, the proportion with $h<Z$ is
at most
$$
 \exp(1)\prod_{r\mid R}(1+\exp(-\log r/\log Z))/2
 \le \exp(1-c\log R/\log Z)
$$
for some absolute $c>0$, by the bound $\log r/\log Z\le4$.
Otherwise choose $r>Z^4$. When $h<Z$, $g\le ht<Z L^8$.
The possible residues at $r$ number $O(Z^2 L^{16})$ by counting
roots of all powers up to $ZL^8$. At fixed 2-primary component
there are $(r-1)/2^{a_r}\ge(r-1)/(2L^8)$ equally likely residues.
In both cases the cost is $O(B^2 L^{-8})$ using the first divisor bound.

**Large $h$.** Discard $Y<B L^{-8}$ at the same cost.
As $Y\le 2B^2\gamma^2 t/h$, we have
$\gamma\ge Z^{2/5}$ for sufficiently large $m$.
Write $s=\omega(\gamma)$. Except for a negligible set of odd
components,
$$
                         2^s\ge L/\ell^6.                              \tag{6}
$$
Here is the argument to control the exceptional set. If (6) fails,
list the primes of $\gamma$ in increasing order $r_1,\ldots,r_s$.
Some $r_i>\exp(\ell^3)\prod_{j<i}r_j$, since otherwise iteration
gives $\log\operatorname{rad}(\gamma)\le(2^s-1)\ell^3<L/\ell^3$,
whereas $\gamma\le J^2\operatorname{rad}(\gamma)$.
For fixed $\gamma,t$ the order at this $r_i$ divides $\gamma t$.
The fraction of possible odd components is at most
$$
 \frac{2L^8\gcd(r_i-1,\gamma t)}{r_i-1}
 \le \frac{2L^8 J^2 t\prod_{j<i}r_j}{r_i-1}
 \ll L^{64}\exp(-\ell^3).
$$
There are only $\exp(O(\ell^2))$ choices of $\gamma,t$, since
$s=O(\ell)$ primes and their exponents each admit $O(L)$ choices,
and $t\le L^8$. The bound therefore suffices even with all divisors
$h$ and all eligible 2-primary choices. This proves (6) with exceptional
cost $O(B^2 L^{-8})$.

**Summing over the missing primes.** Fix $y_o$ for which some choices
remain. Its set $P$ is now fixed and has size $O(\ell)$ since
$\omega(G)\le\omega(\gamma)+\omega(t)$, $\tau(\gamma),t\le L^8$
and $e=O(\ell)$. For a given $E$ with $u\le\sqrt L$, the number
of 2-primary choices times $2^{-e}$ is at most
$2^{\omega(u)}=L^{o(1)}$, uniformly by the divisor bound.
By (6) the second divisor bound above saves $L^{-1}\ell^6$.
Consequently (3) bounds the remaining contribution in (5) by
$$
 B L^{-1+o(1)}
 \sum_{E:\ u\le\sqrt B} \frac{1}{\prod_{r\in E\setminus P}r}.
$$
The sum over $E\setminus P$ is at most $1+\log L$ by unique
factorization. There are only $L^{o(1)}$ choices for $E\cap P$:
for any fixed $0<\eta<1$ their number is at most
$$
 L^{\eta/2}\prod_{r\in P}(1+r^{-\eta})
 \le L^{\eta/2}\exp(O_\eta(\ell^{1-\eta})),
$$
by bounding the $i$-th prime below by $i+1$. Let $\eta$ be arbitrarily
small. This finishes (1). The order of summation matters here.
Choosing a new exceptional set for each $E$ would lose this estimate.

## 4. Consequence and limits

Assume RH and GRH for primitive quadratic Dirichlet characters in this
paragraph only. For $B\le L^{1-\epsilon}$ every nonsquare product of a
subset of the $R_d$ with $d\in D(B)$ has odd valuations at primes
$p>n$ of total logarithmic weight $\gg m$. Indeed the positive product
has squarefree part $b>1$. At primes $n/2<p<n$, $A_n$ reduces to a
nonzero scalar times $X^p$, giving square units for every $R_d$.
The nontrivial quadratic character of conductor at most $4b$ is thus
one at those primes. The smoothed explicit formula of #982 §5 with
a fixed nonnegative nonzero weight supported inside $(1/2,1)$ gives
$n\ll m\log(4b)+m\log^2 n$, hence $\log b\gg m$. Subtract (1).
The further above-degree deletion of #998 §1 also applies in this
range since $B\le L$.

In particular deleting coordinates through the degree preserves every
squareclass relation on this span. A square full product would require
each such nonsquare subproduct to share all its remaining odd valuations
with its complement. The estimate cannot preclude this matching. It
also gives no nonsquare subproduct when all the upper factors are squares.
The residual witness and the fixed conjecture are open.

## Checks

Lean 4.36.0 with the repository pin. The CPython 3.12.16 check uses
every unit representative $1\le x\le m^2$ at odd $3\le m\le101$,
and every unit $1\le x\le1000$ at $m=1155,15015,45045$. For every
$d\mid m^2$ it tests (2) with the largest eligible $U$ under the
least-index choice. All 1,184,569 tests pass, including 335,549
with $\prod U>2$ where (2) improves on $F\le F_d n/d$.
These tests concern orders alone.

~~~sh
lake build Yamamura.Research.OddOrderSelection
lake env leanchecker --verbose Yamamura.Research.OddOrderSelection
python3 Yamamura/Research/check_odd_order_selection.py
python3 -m unittest discover -s tests
python3 scripts/generate_status.py
python3 scripts/verify.py --report .lake/odd-selection.json
~~~
