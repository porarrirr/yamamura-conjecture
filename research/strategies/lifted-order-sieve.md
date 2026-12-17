# Removing primes according to size and order in odd square degrees

Research for [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870)
and [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
[Finite Lean statements](../../Yamamura/Research/LiftedOrderSieve.lean) ·
[Integer checks](../../Yamamura/Research/check_lifted_orders.cpp).

Let $m\ge3$ be odd, $n=m^2$, $L_n=\operatorname{lcm}(1,\ldots,n)$ and
$A=L_n(1+\sum_{t=1}^n X^t/t)$. Throughout, $R_d=\operatorname{Res}(\Phi_d,A)$
for $d>1$ dividing $n$. These integers are positive by nonvanishing and conjugate
pairing. The polynomial $A$ is the same at every conductor. Write
$F_d(p)=\operatorname{ord}_d(p)$ for $(p,d)=1$.
The weight of a set of primes is $\sum_p\log p$, counting each prime once.
A product always means a subset product of the $R_d$.

**What the bounds give.** Assume RH and quadratic Dirichlet GRH for the
following consequences, for sufficiently large $m$. The counting results
in §§1–2a and the integer arguments in §4 are independent of these hypotheses.

* For **every** odd $m$, put $L=\log m$, $1\le B\le L^{2/3-\epsilon}$
  with $0<\epsilon<2/3$ fixed and $D(B)=\{d>1:d\mid n,\ n/d\le B\}$.
  For fixed $0<c<\sqrt{\log 2}$, every nonsquare product from $D(B)$ has
  weight $\gg m$ of odd valuations at primes $p>n$ satisfying
  $p F_d(p)>n\exp(c\sqrt L)$ **simultaneously for all** $d\in D(B)$.
* For **every odd prime power** $m=q^a$, put $h=(q-1)_{\rm odd}$ and
  $A_h=\sum_{f\mid h}\varphi(f)/f$. There is an absolute $\kappa>0$
  such that every nonsquare product, allowing **all** $2a$ conductors,
  has weight $\gg m$ of odd valuations at primes $p\ne q$ satisfying
  $$
     \min_{1\le i\le2a}\frac{p F_{q^i}(p)}{q^i}
       =\frac{p F_n(p)}n>\frac{\kappa m}{a A_h}.                    \tag{1}
  $$
  These primes necessarily exceed $n$ if all selected conductors satisfy
  $d\ge m a A_h/\kappa$. In particular the top factor alone, if nonsquare,
  needs $p>n$ with $p F_n(p)>\kappa m^3/(a A_h)$, with the stated weight.
  The exponent $a$ may grow. The proof also gives a version measuring
  lifts beyond $n$.

* For bounded $k=\omega(m)$ one can use **all** conductors and retain
  just $p\nmid n$ with $p F_n(p)>n m^{1/(2^k-1)-\epsilon}$ for fixed
  small $\epsilon>0$. If $m$ is composite, the factor at its least
  prime divisor is nonsquare for large $m$. Thus a square full product
  forces shared odd support of weight $\gg m$ even after this deletion.

Equivalently, retaining just the indicated coordinates preserves all
squareclass relations for the stated families. If the entire product is
square, the complement of any nonsquare subproduct must match these odd
valuations. For prime roots, these bounds still need a nonsquare subproduct as input.

### Inputs and comparison

We use the unramified divisibility $F_d(p)\mid v_p(R_d)$ from
[#991 §1](https://github.com/porarrirr/yamamura-conjecture/blob/4328b975a6a5e5f7bdfe06519f1a58c175cc91d9/research/strategies/cyclotomic-valuation-order.md).
For $p\le n$, $p\nmid d$, $p\mid R_d$, we also use $p F_d(p)<n$ from
[#986, `actual_order_lt`](https://github.com/porarrirr/yamamura-conjecture/blob/3a210c7a4fa6ecbfb98984cfcefbfcc0c409aafe/Yamamura/Research/HarmonicOrbitJets.lean).
Indeed if $p^e\le n<p^{e+1}$, the irreducible factor at a primitive root
divides the nonzero-root part of the leading harmonic polynomial of
length $\lfloor n/p^e\rfloor$, so $F_d(p)<\lfloor n/p^e\rfloor$.

[#982](https://github.com/porarrirr/yamamura-conjecture/blob/1b4ea3251e5e0e25044f9a55ff6aa57c7a1a4d66/research/strategies/top-odd-order.md)
removes $p\le n$ on $D(B)$. Section 1 treats a further range above $n$.
For prime roots,
[#326 §3](https://github.com/porarrirr/yamamura-conjecture/blob/e3952d4f283eef45a53be7db1acf744ec67b77a8/research/strategies/prime-square-large-collision-scale.md)
obtains a bound of order $q^3/(A_h\log q)$ and removes the log loss
for restricted orders. Section 2 removes that loss across **all** orders,
including those comparable to $q$, and treats arbitrary powers.
[#328](https://github.com/porarrirr/yamamura-conjecture/blob/2c3c60471ee0d6fe78de4c655278e697b40a643e/research/strategies/prime-square-all-degree-lift-product-budget.md)
uses products of primes and considers growing lift depths. Our optional
extension is only to fixed multiples of $a$.

## 1. Above the degree for every odd root

**Counting claim.** For $B\le L$ and $Y=\exp(c\sqrt L)$, the primes
$p>n$ with $p F_n(p)\le nY$ and odd valuation at some $R_d$,
$d\in D(B)$, have weight $O_c(m\exp(-\delta\sqrt L))$ for some $\delta>0$.

Write $R=\operatorname{rad}(m)$, $W=n/R$ and $k=\omega(m)$. Fix $d$
and $f=F_n(p)<Y$. At each $r^b\Vert m$ the unit group modulo $r^{2b}$
is cyclic of order $r^{2b-1}(r-1)$. If $r\mid d$, the projection modulo
$r$ has odd order, since $F_d(p)$ is odd. Thus the number of residue
classes modulo $n$ is at most
$$
 (f,W)\prod_{r\mid m}\gcd(f,t_r)
 \ \le\ (f,W)\min(f^k,\,m\,2^{-k}\sqrt B),
 \qquad
 t_r=\begin{cases}
 (r-1)_{\rm odd}&r\mid d,\\
 r-1&r\nmid d.
 \end{cases}
$$
Indeed one can count all elements with order dividing $f$ in the local
subgroups. The product $u$ of the distinct primes of $m$ absent from
$d$ satisfies $u^2\mid n/d$, so the lost factor $2^{\omega(u)}$
is at most $\sqrt B$. Each class contributes at most $Y/f$ integers
in $(n,nY/f]$. There are at most $B$ choices of $d$.

For fixed $0<\eta<1$, grouping by $(f,W)$ gives
$$
 \sum_{f\le Y}\frac{(f,W)}{f}
 \le(1+\log Y)\#\{v\mid W:v\le Y\}
 \le(1+\log Y)Y^\eta\exp\big(O_\eta(k^{1-\eta})\big).
$$
For the last inequality majorize the count by
$Y^\eta\prod_{r\mid m}(1-r^{-\eta})^{-1}$ and bound the $i$th prime
from below by $i+1$. Hence the weight is bounded by
$$
 B^{3/2}\log(nY)(1+\log Y)Y^{1+\eta}
 \exp\big(O_\eta(k^{1-\eta})\big)\min(Y^k,m2^{-k}).
$$
Choose $\eta$ small enough to place $b$ strictly between
$(1+\eta)c/\log 2$ and $1/c$. If $k\le b\sqrt L$, the first option
in the minimum is at most $m^{bc}$, with $bc<1$.
Otherwise $k^{1-\eta}=o(k)$ uniformly and the second option saves
$\exp(\delta\sqrt L)$ even after accounting for $Y^{1+\eta}$
and the logarithmic factors. This proves the claim.

The kernel of reduction of units from $n$ to $d$ has size at most
$n/d$, so $F_n(p)\le B F_d(p)$. Apply the claim with a slightly larger
$c'<\sqrt{\log 2}$ to absorb $B$ and exclude a small value of **any**
$p F_d(p)$ in this range.

## 2. All odd orders at every lift level of a prime power

Let $m=q^a$, $q$ an odd prime. For $p\ne q$ put
$f=F_q(p)$ and $w=v_q(p^f-1)$. For any fixed integer $H\ge2$ and
$1\le Y\le m$, we claim the uniform bound
$$
 \sum_{\substack{p\ne q,\ f\mid h\\ p f\le Y q^{\min(w,Ha)}}}\log p
 \ll_H a A_h Y + m^{1-\delta_H},\qquad \delta_H>0.                     \tag{2}
$$
Here and below $p$ denotes a prime. Neither $p>n$ nor divisibility of
a resultant is required in (2).

By LTE, $F_{q^i}(p)=f q^{\max(0,i-w)}$. In particular the ratio
$p F_{q^i}(p)/q^i=p f/q^{\min(i,w)}$ decreases weakly with $i$.
For $j=\min(w,Ha)$ the prime is counted by
$$
 1\le p\le T=\lfloor Y q^j/f\rfloor,\qquad F_{q^j}(p)=f.              \tag{3}
$$
We can sum over all $1\le j\le Ha$ and $f\mid h$. For $H=2$ this
covers every prime with odd order at $q$ for which $p F_n(p)\le nY$.
The union over lower conductors costs no further factor.

### An interval estimate uniform in the dilation

Write $N=q^j$ and $E_f$ for the elements of exact order $f$ in the
unit group modulo $N$, so $|E_f|=\varphi(f)$. For any integer $t$
coprime to $N$, the count of **integers** in (3) divisible by $t$ is
$$
 \#\{1\le k\le T/t:tk\bmod N\in E_f\}
   = X/t + O_H(m^{1-\beta}),\qquad X=T\varphi(f)/N,                    \tag{4}
$$
with $\beta=\beta(H)>0$. We need the power saving even when $T$ is
near or below a single period.

For $s\mid f$ let $U_s$ be the subgroup of order $s$. It suffices to
estimate its discrepancy in an interval dilated by a unit. Complete
periods give exactly $s$ elements apiece. On the remaining interval,
$s\le m^{1/2}$ gives error at most $s$. If $s>m^{1/2}$, every nonzero
additive frequency modulo $N$ has conductor $D=q^v$, $1\le v\le j$.
Reduction to $D$ is injective on $U_s$, because its kernel on the
unit group is a $q$-group and $s\mid q-1$. Thus $s<D\le m^H$ and
$s>D^{1/(2H)}$.

Use [Bourgain, Remark (2) after Corollary 3, p. 351](https://comptes-rendus.academie-sciences.fr/mathematique/item/10.1016/j.crma.2007.01.019.pdf#page=3),
which states the subgroup estimate of his 2005 paper for arbitrary
modulus. At a primitive frequency modulo $D$ the absolute sum over
the image subgroup is at most $sD^{-\tau}$ for some $\tau(H)>0$.
This applies after multiplication of the frequency by $t^{-1}$ as
well. It bounds every nonzero frequency modulo $N$ by
$s m^{-\tau/2}$. The normalized Fourier coefficients of an interval
have $\ell^1$ norm $O(\log(2N))$, by summing the geometric progression
bound $\min(1,1/(2\|b/N\|N))$ at nonzero $b$. Fourier inversion gives
a power saving relative to $m$, since $s\le q-1\le m$.

Finally $\mathbf1_{E_f}=\sum_{s\mid f}\mu(f/s)\mathbf1_{U_s}$.
The divisor bound $\tau_0(f)=m^{o(1)}$ absorbs the cost of inversion
after decreasing the exponent. Replacing $\lfloor T/t\rfloor$ by
$T/t$ in the main term costs at most one. This proves (4).

### Sieving the integer count

Take $0<\beta<1$ in (4), $z=\lfloor m^{\beta/8}\rfloor$ and let
$\mathcal D$ consist of squarefree $d\le z$ prime to $q$. Put
$$
 G=\sum_{d\in\mathcal D}1/\varphi(d),\qquad
 \frac{\lambda_d}{d}=\frac1G\sum_{\substack{v\in\mathcal D\\d\mid v}}
       \frac{\mu(v/d)\mu(v)}{\varphi(v)} .
$$
Then $\lambda_1=1$, $|\lambda_d|\le d$ and $\sum_d|\lambda_d|\le z^2$.
Grouping by radicals and allowing all prime powers gives
$G\ge\sum_{k\le z,\,q\nmid k}1/k\ge (1-1/q)\log z$. Indeed the sum
of $1/k$ over all $k$ with radical $d$ is $1/\varphi(d)$.
Since $\mathcal D$ is divisor closed, inversion gives
$\sum_{d\in\mathcal D,\,v\mid d}\lambda_d/d=\mu(v)/(G\varphi(v))$
for $v\in\mathcal D$. Using $\sum_{v\mid(d,e)}\varphi(v)=(d,e)$,
$$
 \sum_{d,e\in\mathcal D}\frac{\lambda_d\lambda_e}{[d,e]}
  =\sum_{v\in\mathcal D}\varphi(v)
        \left(\sum_{\substack{d\in\mathcal D\\v\mid d}}
            \lambda_d/d\right)^2=1/G.
$$

For a prime $p>z$ the square $(\sum_{d\in\mathcal D,\,d\mid p}\lambda_d)^2$
is one. Sum this nonnegative square over all integers satisfying (3),
expand, and apply (4) with $t=[d,e]$. We get at most
$X/G+O_H(z^4m^{1-\beta})$ primes above $z$ per pair $(j,f)$.
Now $X\le Y\varphi(f)/f$, $\log p\le(H+1)\log m$ and
$Ha\,\tau_0(h)=m^{o(1)}$. Include the primes up to $z$ once at cost
$O(z\log z)$ to obtain (2). In particular, large $f$ in short intervals
does not introduce an extra $\log m$.

**Lean scope.** `order_at_power`, `reduce_cut` and `cut_at_top`
verify the arithmetic reduction. `prime_bound`, `layer_bound` and
`lifted_prime_bound` verify the finite sieve and union bound for
integer $Y=K$ with explicit hypotheses on the weights and progression
errors. For real $Y\ge1$ one may round up at cost at most a factor two
in the main term (the proof of (4) also works for this rounding).
The construction and estimates of the weights, the Fourier argument,
the asymptotics and the applications to resultants are paper arguments.

## 2a. A bound using the full unit group at an arbitrary odd square

There is a second extension that does not restrict the parity of the
orders. Define
$
 \mathcal B(m)=\frac n{\varphi(n)}
       \sum_{x\in(\mathbb Z/n)^\times}\frac1{\operatorname{ord}_n(x)},
 \qquad k=\omega(m),\quad \theta_k=\frac1{2^k-1}.
$
Uniformly for $1\le Y\le m$, for some absolute $\delta>0$,
$
 \sum_{\substack{p\nmid n\\ p F_n(p)\le nY}}\log p
    \ll Y\mathcal B(m)+m^{1-\delta},\qquad
 \mathcal B(m)\le m^{1-\theta_k+o(1)}.                              \tag{2a}
$
The sum ranges over primes of **all** sizes. The second bound is useful
in particular for bounded $k$. The factor $n/\varphi(n)$ is part of
the main term. Compare [#982 §2](https://github.com/porarrirr/yamamura-conjecture/blob/1b4ea3251e5e0e25044f9a55ff6aa57c7a1a4d66/research/strategies/top-odd-order.md)
for a reciprocal sum on odd-order subgroups and the earlier argument
using the sizes of primes in ascending order.

### Partition by the individual lift depths

Write $m=\prod_{i=1}^k r_i^{a_i}$ in increasing prime order,
$M_i=r_i^{a_i}$. For a unit $x$ represented by an integer, record
$
 f_i=\operatorname{ord}_{r_i}(x),\quad
 j_i=\max\{1\le j\le2a_i:x^{f_i}\equiv1\bmod r_i^j\},\quad
 B_i=r_i^{2a_i-j_i}.
$
By the local order formula the order at $r_i^{2a_i}$ is $f_i B_i$.
Within this class the global order is
$
 F=\operatorname{lcm}_i(f_i B_i)=t\prod_i B_i,\qquad
 t=\frac{\operatorname{lcm}_i f_i}{\gcd(\operatorname{lcm}_i f_i,\prod_i B_i)}.
$
Indeed each $f_i$ is coprime to $B_i$ and the $B_i$ are pairwise
coprime. Set $N=\prod_i r_i^{j_i}$, so $F=t n/N$.
Let $\rho$ be the class size divided by $n$. We have
$\rho\le \prod_i\varphi(f_i)/N$ by ignoring the upper restrictions
on the depths.

To count this class up to $T=\lfloor nY/F\rfloor$, first impose
exact order $f_i$ modulo $r_i^{j_i}$. For each $j_i<2a_i$, remove
the same order modulo $r_i^{j_i+1}$ by inclusion-exclusion. Thus each
term has modulus $Q\mid n$, obtained from $N$ by raising some exponents
by one. Invert the exact orders as in §2. Each resulting term tests
membership in a subgroup $U$ of units modulo $Q$ of size
$\prod_i s_i\le\prod_i f_i\le m$, where $s_i\mid f_i$. All class
choices and all inversion terms together number $m^{o(1)}$. For example
they are bounded by $\tau_0(n)2^k\prod_i\tau_0(r_i-1)^2$.
For any $\eta>0$ use $\tau_0(x)\le C_\eta x^\eta$ and $k=o(\log m)$
(the product of $k$ distinct primes is at least $k!$).

### Uniform interval error for mixed moduli

For a dilation coprime to $n$, the argument for (4) still gives
discrepancy $O(m^{1-\beta})$ for $U$, for some absolute $\beta>0$.
Here is the extra step needed when projection is not injective.
Use the trivial bound for $|U|\le m^{1/2}$. Otherwise write $D>1$ for
the additive conductor of a nonzero frequency modulo $Q$.
If $Q/D\le m^{1/4}$, the image of $U$ has size at least
$|U|/(Q/D)>m^{1/4}\ge D^{1/8}$. Bourgain's estimate at $D$, multiplied
by the size of the kernel, bounds the Fourier sum by
$|U|D^{-\tau}\le m^{1-\tau/4}$ for absolute $\tau>0$.
The normalized interval coefficients have total absolute sum $O(\log(2Q))$.
If $Q/D>m^{1/4}$, the normalized coefficients at frequencies of this
conductor sum in absolute value to $O((D/Q)\log(2D))$ by the geometric
progression bound at fractions $b/D$. Use the trivial Fourier sum bound
$m$ and sum over at most $\tau_0(n)=m^{o(1)}$ choices of $D$.
Dilation by a unit permutes each conductor. This proves the assertion.

After inversion the count of multiples of $u$ coprime to $n$ is
$\rho T/u+O(m^{1-\beta'})$ with some fixed $\beta'>0$. The density is
exactly $\rho$ because each term is periodic modulo a divisor of $n$
and a complete period modulo $n$ counts the specified class. Apply the
sieve of §2 with weights supported on squarefree integers coprime to $n$,
$z=\lfloor m^{\beta'/8}\rfloor$ and $G\ge(\varphi(n)/n)\log z$.
For the last bound, split each integer into its part supported on
primes of $n$ and its coprime part, and bound the reciprocal sum over
the former by $n/\varphi(n)$. Summing the errors over all classes still
saves a fixed power of $m$. The main terms, after weighting primes by
at most $3\log m$, are bounded by a constant times
$
 \frac n{\varphi(n)} \sum_{\rm classes}\rho\,\frac{nY}{F}
    =Y\mathcal B(m).
$
This proves the first bound in (2a).

### The exponent for a bounded number of prime factors

Write $P_i=\prod_{u\le i}M_u$, $P_0=1$ and $H_0=\prod_i f_i$.
Since $f_i\mid t\prod_u B_u$ and $f_i<r_i$, no $B_u$ with $u\ge i$
can supply a factor of $f_i$. Hence
$
  \left(\prod_{u<i}f_u\right)f_i\le t\prod_{u<i} f_u B_u\le tP_{i-1}^2.
$
Use $f_u\le M_u$ on the remaining tail. This gives
$P_i H_0\le tm P_{i-1}^2$. Iterating,
$
  m H_0^{2^k-1}\le (tm)^{2^k-1},
  \qquad
  \rho\,n/F\le H_0/t\le m^{1-\theta_k}.
$
The integer inequality is `mixed_order_bound` in Lean, with the
divisibility, coprimality and size hypotheses exposed. Sum over
$m^{o(1)}$ classes and use $n/\varphi(n)=m^{o(1)}$ to finish (2a).
The saving has no fixed positive exponent when $k$ grows without bound.

## 3. Passing to actual odd valuations

For a positive integer $V$ put $b(V)=\prod_{v_p(V)\ {\rm odd}}p$.
The first-band argument of [#982 §5](https://github.com/porarrirr/yamamura-conjecture/blob/1b4ea3251e5e0e25044f9a55ff6aa57c7a1a4d66/research/strategies/top-odd-order.md)
gives, under RH and quadratic Dirichlet GRH, an absolute $c_0>0$ with
$$
   V\text{ a nonsquare product}\quad\Longrightarrow\quad
   \log b(V)\ge c_0 m.                                                 \tag{5}
$$
This step has no restriction on the selected conductors. At all primes
$\ell\in(3n/4,9n/10)$, $A$ reduces to a unit times $X^\ell$.
Every $\Phi_d$ here has even degree and constant coefficient one, so
every $R_d$ is a square unit. For $b(V)>1$ the nontrivial quadratic
character of conductor at most $4b(V)$ agrees there with the trivial
one. The smoothed explicit formula with a fixed interior weight gives
$n\ll\sqrt n\log(4b(V))+\sqrt n\log^2 n$, including the higher powers.
The last term is $o(n)$. This explains the scale in (5).

For general $m$, [#982 (1)](https://github.com/porarrirr/yamamura-conjecture/blob/1b4ea3251e5e0e25044f9a55ff6aa57c7a1a4d66/research/strategies/top-odd-order.md)
bounds the weight of the union of the odd supports at $p\le n$
by $o(m)$ in the given range of $B$. Subtract that bound and §1 from (5).

For $m=q^a$ we can use (2) alone to remove the small ratios from (5).
First $q$ divides no $R_{q^i}$, since modulo $q$ the only surviving
term of $A$ has degree $n$ with a unit coefficient. Every prime of odd
valuation in a product has odd valuation in some factor. Its order at
that conductor is odd by #991, so $f\mid h$. Use (2) with
$Y=\kappa_H m/(a A_h)$, choosing $\kappa_H>0$ sufficiently small compared
with $c_0$ and the constant in (2). Since $a A_h=m^{o(1)}$, the
discarded weight is at most $c_0m/2$ for large $m$. What remains satisfies
$$
 p f > \frac{\kappa_H m}{a A_h}\,q^{\min(w,Ha)}.
$$
For $H=2$ this gives (1). If every selected $d\ge n/Y$, a prime
$p\le n$ dividing any selected factor satisfies $pF_d(p)< n\le Yd$,
so cannot remain. At the prime root $a=1$, a prime of the top factor
even has $F_n(p)=f$ by [#997](https://github.com/porarrirr/yamamura-conjecture/blob/67815d6ff0e3ddc200ecb37babd1b4ce1d6e21d1/research/strategies/full-square-fibre.md).
The counting estimate does not require this additional restriction.

For example, if $q\equiv2\bmod3$ and $n$ has leading ternary digit
two, then $R_{q^i}\equiv2\bmod3$ for every $i$ by #991 §3. Any product
of an odd number of these factors is nonsquare and (1) applies to it.
The full product has an even number of factors. No conclusion about
the parity of its valuations follows just from these signs.

### A forced crossing at every sufficiently large composite root

Assume RH and quadratic Dirichlet GRH. If $k$ is bounded, put
$Y=m^{\theta_k-\epsilon}$ with $0<\epsilon<\theta_k$. By (2a)
the weight removed by discarding $p\mid n$ and $p F_n(p)\le nY$
is $o(m)$. Thus (5) holds with a smaller constant after this deletion
for **every nonsquare product of any of the conductors**. For each
retained prime and every divisor $d>1$ of $n$,
$
      p F_d(p)>Yd,                                                     \tag{7}
$
since reduction modulo $d$ has kernel of size at most $n/d$.
In particular a selected factor with $d\ge n/Y$ cannot be divisible
by such a prime below the degree. This allows a power of $m$ in place
of $B$ in the above-degree conclusion for bounded $k$.

There is a subproduct to which this applies without a separate sign
hypothesis. Suppose $m$ is composite, and let $r$ be its least prime
divisor. The following nonsquareness step also works with unbounded $k$
and is a special case of [#284](https://github.com/porarrirr/yamamura-conjecture/pull/284)
and [#973](https://github.com/porarrirr/yamamura-conjecture/blob/c1aa5fd5988a73d31e6ac2bb842a9304a4aa4f4d/research/strategies/granville-conductors.md).
We have
$
 C=\Phi_r(-2)=(2^r+1)/3\equiv3\bmod 8,\qquad
 \log C=O(r)=O(\sqrt m).
$
If $R_r$ were square, the nontrivial quadratic character of $b(C)$
would be $+1$ throughout $(2n/5,9n/20)$ at primes not dividing $2C$,
by the second-band reduction used below. Omitting the primes of $2C$
costs $O(\log(2C))$ in the smoothed sum over primes. Applying the same
explicit formula as for (5), now with a fixed interior weight in this
second interval, would give
$n\ll m\log(4C)+m\log^2 n+\log(2C)=o(n)$.
Thus $R_r$ is nonsquare for all sufficiently large odd composite $m$.

Consequently, **if the full product is square**, the odd support of
$R_r$ must be shared with its complement with total weight $\gg m$
away from $p\mid n$. For bounded $k$ this holds with (7) at the same
time. In particular for $k=2,3$ the exponents of $m$ in (7) can be
taken arbitrarily close to $1/3,1/7$ respectively from below.
For $k=1$ and $a\ge2$, (1) gives the stronger $Y=\kappa m/(a A_h)$.
Here a shared prime need only occur at **some** other conductor, possibly
well below the top. No crossing of two specified factors and no general
lower bound $p>n$ for these crossings is asserted. For prime roots the
estimate $\log C=O(\sqrt m)$ is unavailable.

## 4. Two finite certificates without a zero hypothesis

Take $q=7\cdot2^{92}+1$, $a=1,6$ and $n=q^{2a}$. Write $K=2^{18}$
and $J=2^{14}$. For these two inputs:

1. The $2a$ classes of $R_{q^i}$ are independent **after deleting**
   every coordinate $p\ne q$ with $pF_n(p)\le Jn$.
2. In the top factor there is an odd valuation at $p>n$ with
   $pF_n(p)>Kn$. At $a=1$ this gives $p>Kn/7$.

These are integer computations with paper reductions. The prime and
the first degree are from #991 §4, which gives a different bound on
**every** prime in a specific sign sector. Our bounds assert existence
and do not prescribe that sector. The two-matrix method follows #982 §6.

**An exhaustive superset.** The program verifies $3^{(q-1)/2}\equiv-1\bmod q$.
Every prime divisor of $q$ is therefore $1\bmod 2^{92}$ and exceeds
$\sqrt q$, proving primality. The only odd possibilities for $f$ are
$1,7$. At $j=\min(w,2a)$, an odd valuation at a prime satisfying the
cut in part 1 must occur among
$$
 p^7\equiv1\bmod q^j,\qquad
 p f\le \begin{cases}
    Jq^j & j<2a,\\
    Kq^j & j=2a.
  \end{cases}                                                         \tag{6}
$$
The larger final cutoff will give part 2. The program verifies that a
seventh root modulo $n$ stays nontrivial modulo $q$. Its seven powers
give all the roots at every level by cyclicity. The residue one has
$f=1$ and the others have $f=7$. For each level and representative it
scans all positive translates in (6), omitting 1. It discards only
proved composites by small factors or a failed Fermat test. Passing a
test is never used to assert primality. Columns are deduplicated.

**Two rank tests.** The rows use primes $\ell$ in increasing order
with $s\ell^u\le n<(s+1)\ell^u$ for $s=1,2$, found by integer roots
and an ordinary interval sieve. Map a Legendre symbol of $-1$ to one
and $+1$ to zero. A row containing a zero symbol is dropped.
In the first band take the symbols of the candidate integers.
Every actual factor is a square unit at those primes because $A$
reduces to a unit times $X^{\ell^u}$. In the second band take the symbols
of $\Phi_{q^i}(-2)$ for $1\le i\le2a$. This is the actual symbol of
$R_{q^i}$ by the [second-band reduction](../../Yamamura/Research/SecondBandCoefficients.lean):
$A$ reduces to a unit times $(X(X+2))^{\ell^u}$ and the first entry
of the resultant is monic. Starting at $x=-2$ and setting $y=x^q$
at each step, we evaluate the symbol of $(y-1)(x-1)$ and replace $x$
by $y$. This computes the symbol of the cyclotomic quotient on all
retained rows.

| $a$ | $u$ | Scanned | 1st band columns / rank | Rows used | Last prime | 2nd band columns / rank | Rows used | Last prime |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 8 | 517267 | 3757 / 3757 | 3758 | 12573881 | 2 / 2 | 3 | 11893933 |
| 6 | 43 | 821533 | 1913 / 1913 | 1919 | 90736091 | 12 / 12 | 15 | 89849731 |

No rows were dropped. If a product has odd support entirely among the
candidates, its support vector lies in the kernel of the first matrix.
Full column rank forces this vector to be zero. The product is then a
square, and full column rank of the second matrix forces the subset to
be empty. Thus every nonempty subset has an odd valuation outside (6).
This proves part 1. For the top factor any $p\le n$ in its support has
$pF_n(p)<n$ and is covered by (6). For $p>n$ with $j<2a$ we have
$F_n(p)\ge q>K$. At $j=2a$ the stronger cutoff in (6) applies.
This proves part 2.

Both degrees start with binary `110`. They have leading ternary digit
two at exponents 119 and 717 respectively. The second matrix itself
certifies that both degrees admit an ordinary second-band witness for
the full product. These are not new members excluded from the residual
set. The outstanding question is how to force some odd support for
the full product at a prescribed residual root. The estimates allow
large shared primes, and (5) cannot be applied to a square.

### Reproduction

Lean and Mathlib 4.36.0, GCC 14.2.0, GMP 6.3.0. The C++ computation
is independent of the Lean build. Its run took 28.53 s with peak RSS
8064 KiB on the development host.

~~~sh
lake exe cache get
lake build Yamamura.Research.LiftedOrderSieve
lake env leanchecker --verbose Yamamura.Research.LiftedOrderSieve
g++ -std=c++17 -O3 -Wall -Wextra -Werror Yamamura/Research/check_lifted_orders.cpp -lgmpxx -lgmp -o .lake/lifted
.lake/lifted
python3 -m unittest discover -s tests
python3 scripts/generate_status.py
python3 scripts/verify.py --report .lake/sieve.json
~~~
