# Products of two primes and the support of upper conductors

Research for [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870)
and [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
The finite implications in §§1–2, the projection in §4 and the
Galois implications in §6 are proved in
[UpperProductEnergy](../../Yamamura/Research/UpperProductEnergy.lean)
and [UpperConductorSupport](../../Yamamura/Research/UpperConductorSupport.lean).
The asymptotic results in §§3–5 are paper arguments. In particular the two analytic inputs
in §3 have **no Lean bridge** here.

* For an odd prime power $q$, general Dirichlet GRH gives at most
  $q^{o(1)}(C+\sqrt{Cq})$ distinct primes through the degree, in the
  union over all degrees $n\le Cq^2$ and all conductors $q^2\mid d\mid n$.
* At degree $m^2$ with $\omega(m)\le k$ and $m$ odd, allow **all**
  conductors $d>1$ with cofactor $m^2/d\le m^\beta$. For fixed
  $0\le\beta<\delta_k=1/(2^k-1)$ the number of such primes is at most
  $m^{1-(\delta_k-\beta)/2+o(1)}$ under the same GRH.
* **Unconditionally**, for $\omega(m)\le2$ the latter count is at most
  $m^{32/33+\beta/2+o(1)}$ for $0\le\beta<2/33$. For $\omega(m)\le3$ one gets
  $m^{54/55+\beta/2+o(1)}$ for $0\le\beta<2/55$. All counts include
  primes of even valuation.
* In the fixed-degree results the same bound covers the union with all
  primes $p>m$ satisfying $p\,\operatorname{ord}_{m^2}(p)\le m^2\lfloor m^\beta\rfloor$,
  including those above the degree. This forces a nonsquare upper
  product to retain odd support outside both ranges under the zero
  hypotheses in §5.

The [unconditional triple argument in #989](https://github.com/porarrirr/yamamura-conjecture/blob/6389b490f0ccb1ad2c4b0482ca1ae0813c1b7afa/research/strategies/upper-projective-triples.md)
has exponent $12/23$ for a prime base and fixed $C$. The $1/2$ here
uses the stronger analytic input. For unrestricted odd roots and
small polylogarithmic cofactors, [#982](https://github.com/porarrirr/yamamura-conjecture/blob/1b4ea3251e5e0e25044f9a55ff6aa57c7a1a4d66/research/strategies/top-odd-order.md)
already obtains an unconditional saving for primes of **odd** valuation.
The bounded-$\omega$ results below allow polynomial cofactors.

## 1. Finite bounds and the two sets of conductors

Put $A_n=\operatorname{lcm}(1,\ldots,n)F_n$ for the truncated logarithm
with constant term one, $R_d(n)=\operatorname{Res}(\Phi_d,A_n)$.
Let $q>1$, $Q=q^2$, $C\ge1$ be integers. Write $\lambda$ for the
Carmichael function and put $I=\varphi(Q)/\lambda(Q)$.
Define two sets of primes (the first line of $\mathcal T$ is
`NearTop`, the union is `TopRange`)

$$
\begin{aligned}
\mathcal P(C,q)&=\{p:\exists n,d,\quad p\le n\le C Q,\ Q\mid d\mid n,\
                                  p\mid R_d(n)\},\\
\mathcal T(C,q)&=\{p\le Q:\exists d>1,\quad d\mid Q,\ Q/d\le C,\
                                  p\mid R_d(Q)\}\\
 &\qquad{}\cup\{p>q:p\,\operatorname{ord}_Q(p)\le CQ\}.
\end{aligned}
$$

For each integer $U\ge1$ with $4U\le Q$, set $D=\lfloor 4U^2/Q\rfloor$.
The hypothesis `IntervalBound q K` asks for an integer $B\ge0$, depending on $U$,
such that $qB\le KU$ and, for every prime $U<\ell\le 2U$ and every
nonprincipal Dirichlet character modulo $\ell$,

$$
             \left|\sum_{a=1}^D\chi(a)\right|\le B.                    \tag{1}
$$

The statements `support_index` and `near_top` bound the size of each set
by the same integer $L(q,IC,K)$, where

$$
L(q,H,K)= H+\omega(q)+\tau(\varphi(Q))(1+\lfloor\log_2 Q\rfloor)
     \left(16H+\left\lfloor\sqrt{4(K+1)Hq}\right\rfloor\right).          \tag{2}
$$

For an odd prime power we have $I=1$ by cyclicity. This specialization
for $\mathcal P$ is `support`. In both estimates the union costs no
factor for the number of conductors.

**Orders from the integer resultants.** Discard $p\le C$ and $p\mid q$,
at a cost of at most $C+\omega(q)$. First consider the primes given by
resultants. In both cases $p\nmid d$. For
$\mathcal P$ this follows from $d/Q\le C$. Let $p^e\le n<p^{e+1}$,
$j=\lfloor n/p^e\rfloor$, so $e\ge1$ and $1\le j<p$. Modulo $p$,
$A_n$ is a nonzero scalar times

$$
           \left(X\sum_{i=1}^j X^{i-1}/i\right)^{p^e}.
$$

Indeed precisely the denominators divisible by $p^e$ survive. The
monic cyclotomic polynomial allows the degree drop in the resultant
and has constant term one. A common irreducible factor therefore
divides the sum after removing $X$, giving
$g=\operatorname{ord}_d(p)<j$. The local proof adapts
[the factor extraction in #986](https://github.com/porarrirr/yamamura-conjecture/blob/3a210c7a4fa6ecbfb98984cfcefbfcc0c409aafe/Yamamura/Research/HarmonicOrbitJets.lean).

Write $f=\operatorname{ord}_Q(p)$. For $\mathcal P$ we have $f\mid g$,
so $f<p$ and $fp\le CQ$. In the first part of $\mathcal T$ we have
$n=Q$ and
$f\le (Q/d)g$. Indeed $1,p,\ldots,p^{f-1}$ give distinct residues
modulo $Q$ lying over just $g$ residues modulo $d$. Each has at most
$Q/d$ lifts. In the second part of $\mathcal T$ the inequality
$fp\le CQ<Cp^2$ is immediate. Thus for both sets

$$
            f\mid\varphi(Q),\qquad f<Cp,\qquad fp\le CQ.               \tag{3}
$$

**The number of product residues.** The unit group has an element
$u$ of order $\lambda=\lambda(Q)$. For $x^f=1$ and $0\le i<\lambda$,
the map

$$
       (x,i)\longmapsto (xu^i,\lfloor if/\lambda\rfloor)
$$

is injective. The $f$-th power of the first coordinate determines
$if\bmod\lambda$, so the two coordinates determine $if$, then $i,x$.
This proves `roots_by_index`, bounding the number of $f$-th roots by
$I f$. Both the primes of a fixed order and all their pairwise products
belong to these roots.

For $f\le4C$, (3) now gives at most $If(1+\lfloor C/f\rfloor)\le 5IC$
primes. For $f>4C$, every prime has $4p\le Q$ and $f\le Cq$
by (3), splitting at $p=q$. Divide them into intervals $(U,2U]$ for
$U$ a power of two. Nonempty intervals have $4U\le Q$, $fU\le CQ$.
The next section gives the per-interval bound in (2). Sum over at most
$1+\lfloor\log_2 Q\rfloor$ intervals and at most $\tau(\varphi(Q))$
orders.

## 2. Counting the differences of two prime products

Let $P$ be any set of $M$ primes in $(U,2U]$ coprime to $Q$, with
$4U\le Q$. Suppose the number of product residues modulo $Q$ is at most
$R$, with $RU\le HQ$. In §1 take $R=If$ and $H=IC$.

Count ordered quadruples in $P^4$ satisfying $st\equiv\ell w\bmod Q$.
Their number $E$ satisfies $M^4\le RE$ by Cauchy–Schwarz. Exact
integer equalities contribute at most $2M^2$ by unique factorization.
Swapping the two pairs exchanges the two strict inequalities. In the
positive case

$$
             st=\ell w+Qa,\qquad 1\le a\le D\le U<\ell.
$$

With $\ell$ fixed the triple $(a,s,t)$ determines $w$, and
$st\equiv Qa\bmod\ell$. This forgets the primality constraint on $w$.
It leaves an ordinary interval for $a$, even if $P$ is very sparse.

For $S_\chi=\sum_{s\in P}\chi(s)$, the number of such congruence
triples is

$$
  \frac{1}{\ell-1}\sum_{\chi\bmod\ell}
       \overline{\chi(Q)\sum_{a=1}^D\chi(a)}\,S_\chi^2
       \ \le\ \frac{DM^2}{\ell-1}+BM.
$$

The expression is real. The principal term is bounded directly and
the others use (1) with $\sum_\chi |S_\chi|^2\le(\ell-1)M$.
The interval has no two distinct elements equal modulo $\ell$.
Characters vanish at zero and $Qa$ is a unit, so a possible $s=\ell$
or $t=\ell$ creates no error. This proves `triple_bound`.

Summing over $\ell$ and using $\ell-1\ge U$ gives

$$
 E\le 2M^2+8UM^3/Q+2BM^2,\qquad M^2\le8HM+2R(B+1).
$$

Consequently $M\le16H$ or $M^2\le4(R+KHq)$, since $RBq\le KRU\le KHQ$.
This is `square_root`. In §1 we have $R\le Hq$, giving (2).

## 3. Two ways to supply the interval estimate (paper)

Use M. Munsch and I. E. Shparlinski,
[Congruences with intervals and subgroups modulo a prime, (3) and (4)](https://arxiv.org/pdf/1412.0440#page=3).
Here the character modulus is the individual prime $\ell$, the length is
$D$, and the sums start at one. We explain the uniformity in $U$ and
the integer rounding since (1) uses one integer for the entire interval.

**General Dirichlet GRH.** For every $\epsilon>0$ the estimate (4)
there gives $\ll_\epsilon\sqrt{D}\ell^\epsilon$. It applies to all
nonprincipal characters, including the nonreal ones. Take $A(q)$ to be
the maximum of one and the ratios of the absolute sums to $\sqrt D$
over primes $\ell\le q^2$, nonprincipal characters and $1\le D<\ell$.
Thus $A(q)=q^{o(1)}$. For $D=0$ take $B=0$. Otherwise $q\le 2U$ and
$B=\lceil A(q)\sqrt D\rceil$ satisfies $Bq\le2(A(q)+1)U$.
Taking $K=\lceil 2(A(q)+1)\rceil$ gives the required estimate.

**Without a zero hypothesis.** In (3) of the same reference take
$\nu=1,2$, respectively Pólya–Vinogradov and Burgess. For $D>0$
we have $D\le U<\ell\le 2U\le Q$. Uniformly in this range,

$$
\begin{aligned}
  \frac qU\left|\sum_{a\le D}\chi(a)\right|
   &\le q^{o(1)}\frac qU\min\{\sqrt U,\sqrt D\, U^{3/16}\}\\
   &\ll q^{o(1)}\min\{q/\sqrt U, U^{3/16}\}
   \le q^{3/11+o(1)} .
\end{aligned}
$$

The two functions cross at $U=q^{16/11}$. Take $B$ to be the
ceiling of the maximum sum in absolute value at this $U$, or zero
for an empty set or $D=0$. Rounding costs at most $q/U\le2$ when
$D>0$. Taking the ceiling of the maximum of $qB/U$ over the admissible
$U$ gives $K\le q^{3/11+o(1)}$.

For either input $\tau(\varphi(Q))=q^{o(1)}$ by the divisor bound,
and $\omega(q)=O(\log q)$. With $\eta=0$ under general Dirichlet GRH,
or $\eta=3/11$ unconditionally, (2) gives, uniformly for integer $C\ge1$,

$$
 \max\{|\mathcal P(C,q)|,|\mathcal T(C,q)|\}
 \le q^{o(1)}\left(IC+\sqrt{IC q^{1+\eta}}\right).                       \tag{4}
$$

The $o(1)$ absorbs fixed constants and is independent of $C$.
For an odd prime power $q$ and $\eta=0$ this gives the first claim.

## 4. A power saving with a bounded number of prime factors (paper)

Set $q=m$ odd and $s=\omega(m)\le k$, $m>1$. We quantify the
increasing-prime argument of [#982, §2](https://github.com/porarrirr/yamamura-conjecture/blob/1b4ea3251e5e0e25044f9a55ff6aa57c7a1a4d66/research/strategies/top-odd-order.md).
Write $m=\prod_{i=1}^s r_i^{a_i}$ with $r_1<\cdots<r_s$.
Put $P_i=\prod_{j\le i}r_j$, $T=m/P_s$ and $W=P_s T^2$.
By the Chinese remainder theorem and cyclicity for odd prime powers,

$$
 \lambda(m^2)=\operatorname{lcm}_i r_i^{2a_i-1}(r_i-1),\qquad
 W=\prod_i r_i^{2a_i-1}\mid\lambda(m^2).
$$

Let $J=\lambda(m^2)/W$. Since all $r_j$ for $j\ge i$ are coprime to
$r_i-1$,

$$
 r_i-1\mid J\prod_{j<i} r_j^{2a_j-1}.
$$

In particular $P_1\le 2J$ and $P_i\le 2JT^2 P_{i-1}^2$ for $i\ge2$.
Induction gives $P_i\le(2J)^{2^i-1}T^{2^i-2}$. Hence

$$
 m\le(2JT)^{2^s-1}=(2\lambda(m^2)/m)^{2^s-1},
 \qquad I\le 2m^{1-\delta_k},\quad \delta_k=\frac1{2^k-1}.              \tag{5}
$$

Take $C=\lfloor m^\beta\rfloor$ with $0\le\beta<\delta_k-\eta$.
Substitution in (4) bounds **both** sets by

$$
                   m^{1-(\delta_k-\eta-\beta)/2+o(1)}.                  \tag{6}
$$

In particular with general Dirichlet GRH and $\beta=0$ the exponents
for $k=1,2,3$ are $1/2,5/6,13/14$. Unconditionally $k=2$ gives
$\delta_2-\eta=1/3-3/11=2/33$ and the exponent $32/33+\beta/2$.
The bound is pointwise for all sufficiently large such $m$. It
allows repeated prime factors and does not assert a fixed power
saving uniformly as $k$ grows.

### Three prime factors without a zero hypothesis

One can still obtain a saving when $k=3$ and $\eta=3/11$ by choosing
the modulus. The precise claim, for $0\le\beta<2/55$, is

$$
          |\mathcal T(\lfloor m^\beta\rfloor,m)|
              \le m^{54/55+\beta/2+o(1)}.                              \tag{7}
$$

This concerns $\mathcal T$, with degree fixed at $m^2$. Fix a divisor
$q>1$ of $m$ and write $b=m/q$. The Lean theorem `projected_top` gives

$$
       |\mathcal T(C,m)|\le L(q,I C b^2,K),\qquad I=\varphi(q^2)/\lambda(q^2),
$$

under (1) at $q$. Indeed $p>Cb^2$, $p\nmid q$ imply $p\nmid m$ and
the order modulo $q^2$ divides that modulo $m^2$. Thus (3) at $m$
implies (3) at $q$ with $C$ replaced by $Cb^2$, even when $q^2\nmid d$.

Write $\Lambda_q=\lambda(q^2)$. We will find a divisor satisfying

$$
                \Lambda_q\gg m^{2/55}\max(m,q^{14/11}).                \tag{8}
$$

Then $ICb^2\le Cm^2/\Lambda_q$. The unconditional estimate from §3
bounds (2) by

$$
 m^{o(1)}\left(\frac{Cm^2}{\Lambda_q}
       +\sqrt{\frac{Cm^2 q^{14/11}}{\Lambda_q}}\right),
$$

which gives (7). All chosen $q$ grow at least as a fixed power of $m$,
since $\Lambda_q\le q^2$.

For any $q$ with at most two distinct prime factors, (5) gives
$\Lambda_q\ge q^{4/3}/2$. Thus for these divisors it suffices to show
$\Lambda_q\gg m^{1+2/55}$. Indeed $q^{14/11}\ll\Lambda_q^{21/22}$
and $(1+2/55)/22>2/55$. This also treats $\omega(m)\le2$ by taking $q=m$.

For exactly three distinct prime factors write $m=A B D$, with
$A=r_1^{a_1}$, $B=r_2^{a_2}$, $D=r_3^{a_3}$ in increasing order
of the primes, and $T_i=r_i^{a_i-1}$. Put $\alpha=17/55$.
If $\Lambda_m/m\ge m^\alpha$ take $q=m$, since
$\alpha-3/11=2/55$. Otherwise the first-prime estimate $r_1-1\mid J$
in (5) gives

$$
  A T_2 T_3 \le 2\Lambda_m/m < 2m^\alpha,\qquad
  r_3\ge\sqrt{r_2 r_3}=\sqrt{m/(A T_2 T_3)}\gg m^{19/55}.
$$

The following choices exhaust the remaining cases.

* If $A\le m^{1/5}$, take $q=BD$. Then
  $\Lambda_q\gg q^{4/3}\ge m^{16/15}$.
* If $A>m^{1/5}$ and $r_2\nmid r_3-1$, take $q=BD$. Now $r_3-1$
  is coprime to $q$, and both $q$ and $r_3-1$ divide $\Lambda_q$.
  Therefore $\Lambda_q/m\ge(r_3-1)/A\gg m^{2/55}$.
* If $A>m^{1/5}$ and $r_2\mid r_3-1$, take $q=AD$. The three numbers
  $r_1^{2a_1-1}r_3^{2a_3-1}$, $r_1-1$ and $r_2$ are pairwise coprime
  divisors of $\Lambda_q$. Hence
  $\Lambda_q/m\ge A T_3/(2T_2)\gg A^2/m^\alpha\ge m^{5/55}$.

This proves (8). In particular, dropping the middle prime power in the
last case exploits the copy of $r_2$ already present in $r_3-1$.

## 5. What survives in the squareclass group (paper)

Let $m>1$ be odd. Use either of the following hypotheses.

* General Dirichlet GRH including RH, $\omega(m)\le k$ with fixed $k$,
  and $0\le\beta<\delta_k$.
* Just RH and GRH for primitive quadratic Dirichlet characters,
  with $\omega(m)\le2$ and $0\le\beta<2/33$, or $\omega(m)\le3$
  and $0\le\beta<2/55$.

Set $C=\lfloor m^\beta\rfloor$, $n=m^2$ and
$F(p)=\operatorname{ord}_n(p)$ for $p\nmid n$.
Take any subset $S$ of the conductors $d>1$ dividing $n$ with $n/d\le C$.
Put $V=\prod_{d\in S}R_d(n)$. These factors are positive by
nonvanishing and conjugate pairing. Delete every prime $p\le n$
and every $p>n$ with $p F(p)\le Cn$. For all $S$, the deleted primes
dividing $V$ lie in $\mathcal T(C,m)$ and are at most $Cn$. Thus
(6) or (7) implies

$$
        \sum_{p\text{ deleted},\ v_p(V)\text{ odd}} \log p
           \le |\mathcal T(C,m)|\log(Cn)=o(m).
$$

For clarity we give the other half of the argument from
[#982, §5](https://github.com/porarrirr/yamamura-conjecture/blob/1b4ea3251e5e0e25044f9a55ff6aa57c7a1a4d66/research/strategies/top-odd-order.md).
For every prime $n/2<p<n$, $A_n$ reduces to a nonzero scalar
times $X^p$. Each $\Phi_d$ has even degree and constant term one.
Consequently each $R_d(n)$, and hence $V$, is a square unit modulo $p$.

If $V$ is nonsquare, put $b=\prod_{v_p(V)\text{ odd}}p>1$. The primitive
quadratic character of $\mathbb Q(\sqrt b)$ has conductor at most $4b$
and value one at all the above primes. Use a fixed nonzero nonnegative
smooth weight $w$ of compact support in $(1/2,1)$. The smoothed
explicit formula (8) in #982 bounds the character-weighted von Mangoldt
sum at scale $n$ by $O_w(\sqrt n\log(8b))$. On primes the sum agrees
with the untwisted sum, whose main term is $n\int w$ and error
$O_w(\sqrt n)$. Prime powers of exponent at least two contribute
$O_w(\sqrt n\log^2 n)=o(n)$. Thus $\log b\gg m$ uniformly. Subtraction
gives, for an absolute $c>0$ and sufficiently large $m$,

$$
 V\text{ nonsquare}\quad\Longrightarrow\quad
           \sum_{\substack{p>n,\ p F(p)>Cn\\v_p(V)\text{ odd}}}
                 \log p\ \ge c m.
$$

The retained coordinates preserve the rank of these upper squareclasses.
This is injectivity on their span, compatible with relations already
present. On every retained coordinate and for **each** $d>1$ dividing
$n$, the lifting bound in §1 also gives
$p\,\operatorname{ord}_d(p)>Cn/(n/d)$. If the total product is square,
every nonsquare $V$ as above must share the entire indicated odd support
with its complementary product.

The choice of the extra deleted range is motivated by
[#998](https://github.com/porarrirr/yamamura-conjecture/blob/4115993bcb656437682d636bfd648435fa199c02/research/strategies/lifted-order-sieve.md).
That argument allows unrestricted odd roots with smaller cofactors and
has a stronger conclusion in its prime-power setting. Here the new
range concerns a bounded number of distinct prime factors, polynomial
cofactors and a polynomial cutoff on $pF(p)/n$ simultaneously.

## 6. Exact remaining obstruction

For $\mathcal P$, `lower q n` multiplies all $R_d(n)$ for $1<d\mid n$,
$Q\nmid d$. This uses the original degree $n$ throughout. By `survives`,
a prime $p\le n\le CQ$ outside $\mathcal P(C,q)$ with odd valuation
of this lower product has odd valuation of the full product. With
cyclic units and the finite hypothesis (1), `family` needs more than
$L(q,C,K)$ **distinct** such lower odd primes before testing membership
in $\mathcal P$, across a finite set of odd roots $m\ge3$ with
$n=m^2\le CQ$. It concludes that at least one of those roots has
nonsquare discriminant and symmetric Galois group.
`symmetric` gives the singleton implication for $q=r^a$, $r$ an odd
prime, $a>0$.

For a prime root $m=q$ with $C=1$, the lower product is precisely
$R_q(q^2)$. No lower bound on the number of its odd primes through
the degree is proved. Even a very large squarefree kernel could be
supported entirely above the degree. One needs a surviving odd prime
at **each** residual root, also covering the possibility of square
partial products. Neither sparsity nor rank preservation supplies
such a prime by itself. The universal target remains open.

### Reproduction

Lean 4.36.0 and the pinned Mathlib, Python 3.12.16.
The [finite controls](../../Yamamura/Research/check_upper_square_root.py)
test the exponent inequalities only. The proofs do not use finite
coverage. The script takes every odd $3\le m\le 1{,}000{,}001$ with
$\omega(m)\le3$, tests the lower bound on $\lambda(m^2)$ in (5),
makes the choice in (8), then checks
$(4\Lambda_q)^{55}\ge m^2\max(m^{55},q^{70})$ by integer arithmetic.
All 444,531 inputs pass. The one- or two-prime case occurs 277,751 times.
With three primes the full modulus is used 166,529 times. The remaining
three cases in order occur 165, 44 and 42 times. These are checks of the
modulus choice and do not test resultants or the residual condition.

~~~sh
lake exe cache get
lake build Yamamura.Research.UpperProductEnergy Yamamura.Research.UpperConductorSupport
lake env leanchecker --verbose Yamamura.Research.UpperProductEnergy
lake env leanchecker --verbose Yamamura.Research.UpperConductorSupport
python3 Yamamura/Research/check_upper_square_root.py
python3 -m unittest discover -s tests
python3 scripts/generate_status.py
python3 scripts/verify.py --report .lake/upper-general.json
~~~
