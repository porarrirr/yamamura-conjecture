# Missing primes in upper conductors of arbitrary odd squares

Research for [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
[Lean](../../Yamamura/Research/OmittedOrders.lean) proves the finite inequality in §1.
The application to actual resultants, including all asymptotics, is a paper candidate.
We build on [#982 §§1–5](https://github.com/porarrirr/yamamura-conjecture/blob/1b4ea3251e5e0e25044f9a55ff6aa57c7a1a4d66/research/strategies/top-odd-order.md),
using its compression, Cauchy matrix restriction and sieve. We give details of
the ranges because a change in the order cutoff changes the sieve main term.

Let $m$ be odd, $n=m^2$, $L=\log m$, $\ell=\log L$ and $1\le B\le L$.
For $d>1$ dividing $n$ let
$R_d=\operatorname{Res}(\Phi_d,\operatorname{lcm}(1,\ldots,n) F_n)$
where $F_n=1+\sum_{i=1}^n X^i/i$. Put $\mathcal D=\{d>1:d\mid n,\ n/d\le B\}$.
Uniformly for sufficiently large $m$, without zero hypotheses, we claim
$$
 \sum_{\substack{p\le n\ {\rm prime}\\
       \exists d\in\mathcal D:\ v_p(R_d)\ {\rm odd}}}\log p
                \ \le\ m B L^{-1+o(1)}.                                  \tag{1}
$$
**Update.** [§7](#7-removing-the-final-logarithmic-loss-by-counting-small-prime-factors)
gives a second proof with the stronger bound $O(mB/L)$ for $B\le m^{2/5-\eta}$ with fixed $0<\eta<2/5$
and a tail estimate by the largest missing prime. It uses #1002.

The number of prime factors of $m$ is unrestricted. The previous estimate
in #982 was $O(m B^{3/2}\log(2B)\ell^8/L)$. Here a saving arises when
$B$ grows like a positive power of $L$. In particular (1) is $o(m)$
up to $B=L^{1-\epsilon}$ for fixed $0<\epsilon<1$. The bounds for
bounded $\omega(m)$ in [#998 §2a](https://github.com/porarrirr/yamamura-conjecture/blob/6cd241a80c37e0ab42f026aa48ebc5eeff568b1b/research/strategies/lifted-order-sieve.md)
allow larger cofactors in that setting. [#1000](https://github.com/porarrirr/yamamura-conjecture/pull/1000)
also counts even valuations in its stated ranges.

## 1. The finite counting step

For a finite set $S$ of primes, let $1\le a_r\le r$ for $r\in S$.
For any integer $X\ge1$ define
$$
 G=\operatorname{lcm}_{r\in S}a_r,\quad
 K(u)=\operatorname{lcm}_{r\in S,\ r\nmid u}a_r,\quad
 b(u)=G/K(u),\qquad D=\gcd\left(G,\prod_{r\in S,\ r\le X}a_r\right).
$$
Empty lcms and products are one. Then
$$
             \sum_{1\le u\le X}\frac{b(u)}u
              \le \tau(D)\sum_{v=1}^X\frac1v .                              \tag{2}
$$

For a fixed loss $b$, every $u$ attaining it is divisible by
$w(b)=\prod_{r\in S,\ a_r\nmid G/b}r$. Indeed none of these primes
can be retained. Also $G$ divides $(G/b)\prod_{r\mid w(b)}a_r$,
so $b$ divides the latter product of local orders. Thus $b\le w(b)$
and $b\mid D$ when $u\le X$. The map $u\mapsto (b,u/w(b))$ is injective
and $b/u\le 1/(u/w(b))$. This proves (2). The four Lean declarations
are `forced_bound`, `loss_dvd_budget`, `harmonic_loss` (arbitrary
subset and common multiple of its losses) and `harmonic_budget`.

## 2. The shorter interval attached to a loss

Discard $p\mid n$ at cost at most $\log n$. For a remaining prime in (1)
choose a witnessing $d$, and put
$$
 R=\operatorname{rad}(m),\quad W=n/R,\quad J=m/R,\quad
 u=\prod_{r\mid R,\ r\nmid d}r,\quad X=\lfloor\sqrt B\rfloor .
$$
The primes in $u$ disappear entirely, so $u^2\mid n/d$ and $u\le X$.
Use $f=\operatorname{ord}_d(p)$, $F=\operatorname{ord}_n(p)$,
$g=\operatorname{ord}_R(p)$, $g'=\operatorname{ord}_{R/u}(p)$.
Here and below order modulo one is one. Write
$$
 h=(F,W),\quad Q=n/h,\quad \gamma=(g,W),\quad t=g/\gamma.
$$
The unit group splits into its reduction modulo $R$ and a cyclic component
of order $W$ by the local cyclic groups. Thus $F=\operatorname{lcm}(g,z)$
for some $z\mid W$, $F=ht$, $\gamma\mid h$, $F/g=h/\gamma$.

The norm formula gives $f\mid v_p(R_d)$ by the common residue degree,
so $f$ and $g'$ are odd. If $p^e\le n<p^{e+1}$, $k=\lfloor n/p^e\rfloor<p$,
the reduction of the cleared polynomial is a unit times the $p^e$-th
power of $\sum_{i=1}^k X^i/i$. A primitive $d$-th root $\xi$ is a zero,
so $f< k\le n/p$ after removing $X$.
Moreover $w=f/g'$ satisfies $w^2<2k$. Indeed the lifting formula at each
prime of $d$ gives $d\mid w(p^{g'}-1)$, so $\xi^w$ belongs to
$\mathbb F_{p^{g'}}$ and $\xi$ has degree $w$ over this field.
Group the powers by index modulo $w$. Each row of length $l$ gives
$\sum_{j=0}^{l-1}(\xi^w)^j/(i+jw)=0$.
There are fewer than $l$ rows of that length by the Cauchy determinant
(all indices lie in $[1,k]$ and $w<p$). Writing $k=aw+c$, $0\le c<w$,
gives $c\le a$ and $w-c<a$, as required.
Since $F/f\le n/d\le B$ by reduction of units, we get
$$
         p<Q\min\{B/t,\ 2B^2\gamma^2/h\}.                                 \tag{3}
$$

Now let $a_r$ be the odd part of the order modulo $r$, for $r\mid R$.
With §1 notation, $G=g_{\rm odd}$, $K(u)=g'$. At retained primes the
extra local order from lifting divides the corresponding part of $n/d$.
At a missing $r^{2a}\parallel n$ the local order divides
$\operatorname{ord}_r(p)r^{2a-1}$. Thus
$$
        F/f\ \mid\ \frac{n}{du}\,\frac{g}{g'} .
$$
Indeed $f(g/g')$ is a multiple of both $g$ and $f$. Multiplication
by $n/(du)$ then supplies all required local lifts. In particular,
writing $t_0=G/\gamma$ and cancelling the entire 2-part of $g$ gives
$$
                  p<Q\,\frac{B b(u)}{u t_0}.                               \tag{4}
$$
This depends on $u$ and the local orders, with no further choice of $d$.
Using only (3) at this point would lose the factor from summing over $u$.

## 3. Reductions before sieving

Here are the estimates from #982 §§3–4 with explicit error allowances.
For fixed $u\mid R$, $u\le X$, call the primes of $R/u$ restricted.
Allowed residues $y$ modulo $R$ have odd order at every restricted prime.
Put $s=\omega(R)$ and $e_u=\sum_{r\mid R/u}(v_2(r-1)-1)$.
There are $\varphi(R)2^{-s+\omega(u)-e_u}$ allowed residues.

For fixed $h\mid W$ and $y$ there is at most one possible residue modulo
$Q$. Locally at $r^{2a}\parallel n$, raising a unit to $F$ kills its
principal unit component, hence that component is trivial modulo
$r^{2a-v_r(h)}$. The remaining root of unity is fixed by $y\bmod r$.
This also proves the assertion coordinate by coordinate.
By (3) each pair $(h,y)$ costs at most $B$ integers (take $B$ integral
throughout by rounding down). For any $\gamma\mid W$ we have
$$
   (R/m)2^{-s}\tau(W/\gamma)\le 1/\tau(\gamma),\qquad
   (R/m)2^{-s}\tau(W)\le J^{-1/3}.                                         \tag{5}
$$
The local inequalities are $(j+1)(2a-j)\le a(a+1)\le2r^{a-1}$
for $j=v_r(\gamma)$ and $a\le r^{2(a-1)/3}$.
Consequently the baseline count per $u$ is at most $Bm2^{\omega(u)}$.
Losses of $O(L^{-4})$ relative to this baseline are harmless even
after summing over $u\le X$ and multiplying by $2L$.
Discard $J>L^{12}$ or $2^{e_u}>L^4$ using (5).

Set $U=\exp(L/\ell^2)$. We may discard $h<U$ as follows.

* If all $r\mid R$ are at most $U^4$, a uniform divisor $h$ of $W$ contains
  each prime independently with probability at least $1/2$. The fraction
  with $h<U$ is bounded by
  $e\prod_{r\mid R}(1+\exp(-\log r/\log U))/2\le\exp(1-c\log R/\log U)$
  by the exponential moment, since $\log r/\log U\le4$. This saves
  $\exp(-c'\ell^2)$.
* Otherwise fix $r>U^4$ dividing $R$. It is restricted, occurs once in $m$
  and does not divide $h$. For $t\le L^{10}$ the order modulo $r$ is
  at most $UL^{10}$, giving at most $O(U^2L^{20})$ choices out of
  at least $(r-1)/(2L^4)$. For larger $t$, $p<Q/L^9$.
  Fix the other residues, obtaining a progression of step $Q/r^2$.
  In at most $r^2/L^9+1$ positions the $(r-1)$-st roots of unity modulo
  $r^2$ occur $O(r/L^9+r^{7/8}\log r)$ times. For this last bound
  complete the interval by Fourier inversion. These roots are $x^r$
  for $1\le x<r$, with nonzero frequencies divisible by $r$ giving
  sum $-1$ and all other nonzero frequencies bounded by
  [Heath-Brown and Konyagin](https://doi.org/10.1093/qjmath/51.2.221).
  The normalized interval coefficients have absolute sum $O(\log r)$.

For $h\ge U$ put $H=\prod_{r\parallel m,\ r\mid h}r$. Then
$h/H\le J^3$, so $\log H\ge L/(2\ell^2)$. Fix $h$ and allowed residues
outside $H$. Candidates lie in a progression of step $Q/H$ coprime
to $H$, since every prime of $H$ occurs once in $Q$. Write $A$ for
the allowed subgroup modulo $H$. Its size is $H^{1-o(1)}$ by
$2^{e_u}\le L^4$ and $\omega(H)=o(\log H)$.

In a progression of $N$ positions with step prime to $H$, the count
in any subgroup $A'$ of units is
$$
                  N|A'|/H+O(\sqrt H\,\tau(H)\log(2H)).                      \tag{6}
$$
Average the characters trivial on $A'$. At frequency $j$ the complete
sum of each is at most $\sqrt{H(j,H)}$ by the prime Gauss sum and CRT.
Complete the interval, bounding $\sum_{j\le H/2}\sqrt{(j,H)}/j$
by summing over divisors of $H$ after removing whole periods.
Thus $p<Q/L^4$ saves $O(L^{-4})$ by (6) with $A'=A$.
For the remaining primes (3) implies
$$
            t\le L^5,\qquad \log\gamma\ge 0.4 L/\ell^2.                     \tag{7}
$$

## 4. Many large prime factors of the common order

Write $\gamma=\gamma_s\gamma_l$ with prime factors respectively
$\le X$ and $>X$. We may assume
$$
                        \tau(\gamma_l)\ge L/\ell^6.                         \tag{8}
$$
This is needed because §1 will use up a divisor count at small primes.
First, when $\tau(\gamma)>L^4$ each $y$ allows at most $\tau(W/\gamma)$
values of $h$, so (5) already saves $L^{-4}$. In the remaining case
$\omega(\gamma)=O(\ell)$ and $\log\gamma_s=O(\ell^2)$, since
$\gamma\mid RJ^2$. There are at most $\exp(O(\ell^2))$ choices of
$\gamma,t$ by choosing primes of $R$ and their exponents, and using (7).

If (8) fails, list the primes of $\gamma_l$ as $r_1<\cdots<r_v$.
Then $2^v<L/\ell^6$. Some $i$ satisfies
$$
                      r_i>\exp(\ell^3)\prod_{j<i}r_j .
$$
Otherwise $\log\operatorname{rad}(\gamma_l)\le(2^v-1)\ell^3$
by induction, contradicting (7) after restoring $\gamma_s$ and at most
$J^2$ in repeated powers. This $r_i$ is restricted. Its local order
must divide $g=\gamma t$. For fixed $\gamma,t$, the fraction of allowed
residues satisfying this is at most
$$
  \frac{2L^4\gcd(r_i-1,\gamma t)}{r_i-1}
  \le \frac{2L^4\gamma_s J^2 t\prod_{j<i}r_j}{r_i-1}
  \le \exp(-\ell^3+O(\ell^2)).
$$
Summing over the displayed number of choices and allowing all $h\mid W$
still saves $L^{-4}$ against the baseline for this $u$.

## 5. The sieve with the new interval

Fix $u,h$ and the coordinates off $H$ as in §3. Split $A$ into sets
$E$ with specified exact orders $g$ modulo $R$ and $g'$ modulo $R/u$,
including the fixed coordinates in both orders. Retain only pairs
satisfying (7), (8), $\gamma\mid h$ and $g'\mid g$. In (4) put
$\alpha=B b(u)/(u t_0)$, constant on each such set. We have
$\alpha\le B$ by §1. For any $a$ coprime to $n$, the number of
multiples of $a$ up to $\alpha Q$ in this progression with class in
$E$ is
$$
                  \alpha |E|/a+O(H^{1/2+o(1)}).                           \tag{9}
$$
Indeed $g\mid ht$ and $g'\mid g$, so the number of pairs is at most
$L^5\max_{t\le L^5}\tau(ht)^2=H^{o(1)}$ since $h\le HJ^3$.
Use Möbius inversion on the divisors of both orders. Each term either
fails on the fixed coordinates or cuts out a subgroup of $A$ with
both power constraints. Apply (6) to the $\alpha H/a+O(1)$ positions
of step $aQ/H$. The total absolute coefficient count is $H^{o(1)}$.
This justifies the extra split on $g'$ before using the shorter interval.

For clarity take $z=H^{1/20}$, $M=\sum_{j\le z,(j,n)=1}\mu^2(j)/\varphi(j)$
and Selberg weights
$$
 \lambda_d/d=\sum_{d\mid j,\ j\le z,\ (j,n)=1}
                    \mu(j/d)\mu(j)/(\varphi(j)M).
$$
Then $\lambda_1=1$, $|\lambda_d|\le d$ by squarefree support.
Expanding $\gcd(d,b)=\sum_{j\mid d,\ j\mid b}\varphi(j)$ and inverting
gives $\sum_{d,b}\lambda_d\lambda_b/[d,b]=1/M$ with lcm in the denominator.
Majorize primes above $z$ by the square of the divisor sum of the weights,
using (9) and counting smaller primes trivially. This costs at most
$$
                \alpha |E|/M+O(H^{7/10+o(1)}).
$$
The errors summed over order pairs are $O(|A|L^{-4})$.
Grouping by radicals gives $M\ge\sum_{j\le z,(j,n)=1}1/j$.
Splitting the unrestricted harmonic sum into its part supported on
primes of $n$ and its coprime part gives
$1/M\ll (R/\varphi(R))\ell^2/L$.

It remains to sum $\alpha|E|$. Sum first over allowed $y$ and count
at most $\tau(W/\gamma)$ choices of $h$. Decompose each $y$ into the
odd-order component $y_0$ and its 2-primary component. The former
ranges over a common set for all $u$, of size
$\varphi(R)2^{-s-e_*}$ with $e_*=\sum_{r\mid R}(v_2(r-1)-1)$.
For each $y_0$, the quantities $G,\gamma,t_0$ and the local $a_r$
are fixed. The 2-primary component is trivial outside $u$ and has
at most $2^{e_*+\omega(u)}$ choices. Any relaxed restrictions only
enlarge the sum. Since $2^{\omega(u)}\le L^{o(1)}$ uniformly for
$u\le X$, (2) gives for this $y_0$
$$
 \sum_{u\mid R,\ u\le X}2^{e_*+\omega(u)}\frac{B b(u)}{u t_0}
 \le 2^{e_*} B L^{o(1)}\frac{\tau(D)}{t_0}
 \le 2^{e_*} B L^{o(1)}\tau(\gamma_s).
$$
Indeed $D$ is supported on primes $\le X$ and divides $G=\gamma t_0$,
so $D\mid\gamma_s t_0$ and $\tau(t_0)\le t_0$. By (5) and (8),
$$
       2^{-s}\tau(W/\gamma)\tau(\gamma_s)
            \le (m/R)/\tau(\gamma_l)\le (m/R)\ell^6/L .
$$
Multiply by the number of $y_0$ and the sieve factor, taking this
uniform bound inside the sum over $y_0$. This gives at most
$m B L^{-2+o(1)}$ primes. All discarded counts together are
$O(BmL^{-4}\sum_{u\le X}2^{\omega(u)})=O(BmL^{-3})$ apart from primes
of $n$. Multiplication by $2L$ and restoring those primes proves (1).

## 6. Consequences and scope

Assume RH and GRH for primitive quadratic Dirichlet characters.
For fixed $0<\epsilon<1$ let $B\le L^{1-\epsilon}$.
For any subset of $\mathcal D$ write $V$ for the product of its $R_d$.
These are positive by conjugate pairing and nonvanishing. Then
$$
 V\text{ nonsquare}\quad\Longrightarrow\quad
      \sum_{p>n,\ v_p(V)\ {\rm odd}}\log p\gg m .
$$
Indeed #982 §5 gives total logarithmic weight $\gg m$ uniformly.
To recall the argument, at every prime in $(3n/4,9n/10)$ the cleared
polynomial reduces to a scalar times $X^p$, so each resultant is a square
unit by the even degree and constant term one of $\Phi_d$. The primitive
quadratic character associated with the squarefree kernel $b>1$ of $V$
therefore agrees with the trivial character at these primes. With a fixed
nonnegative nonzero smooth weight compactly supported in $(3/4,9/10)$,
the smoothed explicit formula of #982 (8) bounds the twisted von Mangoldt
sum by $O(m\log(8b))$ while the untwisted sum is $\gg n$. Higher prime
powers cost $O(m\log^2 n)$. This forces $\log b\gg m$. Subtract (1).
One may further delete $p>n$ with $pF\le n\exp(c\sqrt L)$ for fixed
$0<c<\sqrt{\log 2}$ by [#998 §1](https://github.com/porarrirr/yamamura-conjecture/blob/6cd241a80c37e0ab42f026aa48ebc5eeff568b1b/research/strategies/lifted-order-sieve.md),
which only requires $B\le L$ for that deletion.

In fact the surviving coordinates can be required to satisfy
$p\,\operatorname{ord}_d(p)>n\exp(c\sqrt L)$ simultaneously for every
$d\in\mathcal D$. Use any $c<c'<\sqrt{\log 2}$ in the deletion and
$F/\operatorname{ord}_d(p)\le B$.

There is a way to state a conclusion without assuming $V$ nonsquare.
It still uses the two zero hypotheses. For any nonempty subset
$S\subseteq\mathcal D$ put $A=\prod_{d\in S}\Phi_d(-2)$, with $V$
formed from the same $S$. On the simultaneous coordinates just described,
at least one of $A,V$ has odd support of logarithmic weight $\gg m$.
To see this when $V$ is square, take $d_0=\max S>3$ for large $m$.
By [#994, the base-two characteristic prime theorem](https://github.com/porarrirr/yamamura-conjecture/blob/77dd713056f32c97174e101da8684b023f7ccc42/research/strategies/characteristic-jacobi.md)
there is an odd-valuation prime of $2^{2d_0}-1$ of order $2d_0$
for 2. It has order $d_0$ for $-2$ since $d_0$ is odd. Hence it
occurs to odd order in $\Phi_{d_0}(-2)$ and in no smaller factor,
so $A$ is nonsquare. At primes in $(2n/5,9n/20)$ the reduction of the
cleared polynomial is a scalar times $(X(X+2))^p$. Thus away from
divisors of $A$ the quadratic character of $A$ is $+1$ since $V$ is square.
Each prime $p\mid A$ with $p\nmid n$ has order $d$
for $-2$ for some $d\in S$ by separability, so $p=1+jd$.
Up to $n\exp(c\sqrt L)$ there are $O(B^2\exp(c\sqrt L))$ such primes,
of total weight $o(m)$. The same explicit formula in this second
interval therefore gives the claim after deleting all primes up to
that bound. This extends the paired assertion of #982 (10) to the
larger range and the simultaneous cutoff. The auxiliary coordinate
cannot substitute for a nonzero valuation of the actual full product.

Thus the surviving coordinates preserve all relations between the upper
squareclasses. If the full product is square, every nonsquare upper
subproduct must share this whole odd support with its complement. The
first unresolved step is to force an odd prime valuation that survives
the complement at each residual root, including roots where every upper
factor is square. Neither the existence of a nonsquare upper product nor
independence from the lower factors follows here. The same limitation
applies to prime roots.

## 7. Removing the final logarithmic loss by counting small prime factors

This is a separate paper argument added after the first version. Concurrent
[#1001](https://github.com/porarrirr/yamamura-conjecture/pull/1001) and
[#1003](https://github.com/porarrirr/yamamura-conjecture/pull/1003) have
related reductions. The stronger starting point here is
[#1002 §§1–4, revision 4332ec56](https://github.com/porarrirr/yamamura-conjecture/blob/4332ec56119615e98c2979934a36903ec50722be/research/strategies/odd-order-support.md).
We use its estimates below and restart its growth recursion after the
small primes. The Lean results of §1 apply to the first argument only.
The subsequent [revision 08b6a290 of #1002](https://github.com/porarrirr/yamamura-conjecture/blob/08b6a290fc92154af096780b0176c62fccab644c/research/strategies/odd-order-support.md)
also removes the logarithmic factor for $B\le L$, by obtaining a totient
weight. The small-prime count here gives decay in the largest omitted
prime and allows a larger cutoff.

**Claim.** Fix $0<\eta<2/5$. For all sufficiently large odd $m$ and $1\le B\le m^{2/5-\eta}$
the left side of (1) is
$$
                             O(m B/\log m).                                \tag{10}
$$
In the same range, if only witnesses $d$ missing some prime of $m$
larger than $Z\ge1$ are counted, the bound improves to
$O((mB/L)Z^{-1/256})$. In particular the first assertion of §6 now
holds for $B=o(L)$, with no conditions on the factorization of $m$.
Constants in §7 may depend on $\eta$. The simultaneous cutoff in §6 still uses $B\le L$.

### 7.1. The estimate at one modulus

**Reset notation for §7.** Let $u$ contain the *whole prime powers*
of $m$ at primes absent from $d$, and $M=m/u$. Write
$N=M^2$, $l=\log M\asymp L$, $R=\operatorname{rad}(M)$,
$J=M/R$, $W=N/R$. We have $u\le\sqrt B$ and $(u,M)=1$.
For a prime coprime to $m$ under consideration put
$F=\operatorname{ord}_N(p)$, $g=\operatorname{ord}_R(p)$,
$j=F/g$. As in #1002 §1,
$$
                 F\text{ odd},\quad pF<BN,\quad pj^2<2B^2N .
$$
Indeed $N/d\le B/u^2$, and $F/f\mid N/d$ since the prime supports
of $N,d$ agree. Apply §2 with $g'=g$ and $n=u^2N$.

Choose $y$ uniformly in the odd order subgroup modulo $R$, independently
in the local groups of sizes $h_r=(r-1)/2^{v_2(r-1)}$.
Write $g$ for its order, $\gamma=(g,W)$, $t=g/\gamma$,
$s=\omega(\gamma)$, $D=W/\gamma$, $r_*=\max_{r\mid R}r$ and
$e=\sum_{r\mid R}(v_2(r-1)-1)$. The prime log weight for fixed $u$
is bounded, for an absolute $\delta>0$, by
$$
 \ll BM\,\mathbb E_y\left[
   \frac{\tau(D)}{J2^{\omega(R)+e}t}
   \mathbb E_{j\mid D}\min(1,2Bg/j)\right]+M^{1-\delta},                    \tag{11}
$$
where the inner expectation uses the uniform divisor distribution.
This is the mixed-modulus sieve of #1002 §§2,4. Specifically in the cyclic
component of order $W$, $j$ has multiplicity $\gamma\varphi(j)$,
which divided by $F$ is at most $1/t$. The sieve applied to each
local-order class has interval endpoint $BN\min(1,2Bg/j)/F$.
The discrepancy estimate there uses [Bourgain, remark (2) after
Corollary 3](https://www.numdam.org/item/10.1016/j.crma.2007.01.019.pdf#page=3)
at primitive frequencies. It is uniform in the interval length by
subtracting complete periods. Thus (11) holds also for the enlarged
range of $B$, since $\log(BN)=O(l)$ and the number of local classes
and sieve errors are unchanged.

We recall two more bounds from #1002 §4, checking the dependence on $B$:
$$
 \frac{2^s\tau(D)}{2^{\omega(R)}}\ll J^{3/4},\qquad
 \mathbb E_{j\mid D}\min(1,2Bg/j)
       \ll \frac{\log(2\gamma r_*)+\log J+\log t}{l}.                      \tag{12}
$$
For $r^a\parallel M$ the local contribution on the left of the first
bound is at most $2a-1\le r^{3(a-1)/4}$ for $r\ge5$, and at most
a constant times $3^{3(a-1)/4}$ at the single prime 3. For the second,
put $a=\eta/4$. Since $l\ge(4/5+\eta/2)L$, we have
$\log B\le(1/2-4a)l$. If $\log g\ge a l$ use the trivial bound.
Otherwise $\log D\ge(1-a)l$.
For a uniform divisor $j$ the mean of $\log j$ is $(\log D)/2$
and its variance is at most $(\log r_*+2\log J)\log D$ by independent
exponents. Use Chebyshev below $(1/2-2a)l$, at least $3al/2$ below
the mean, with $\log D\le 2l$. Above that point the integrand
is at most $2\exp(-al)\ll_\eta 1/l$.

### 7.2. Extra decay from a dense set of small primes

Fix any $Y\ge2$, and let $k$ count primes of $M$ up to $Y$.
We prove that (11) is at most
$$
 \ll \frac{BM}{l}\min\left(1,\frac{1+\log Y}{(1+k)^{1/64}}\right)
                      +M^{1-\delta}.                                      \tag{13}
$$
The minimum is useful even when $Y$ grows with $m$.

List the primes of $\gamma$ increasingly as marks. Let $P_i$ be the
product of the first $i$ marks. From the trial estimate in
[#1002 §3](https://github.com/porarrirr/yamamura-conjecture/blob/4332ec56119615e98c2979934a36903ec50722be/research/strategies/odd-order-support.md)
there is a nonnegative $X_0$ with $\Pr(X_0>x)\ll e^{-x}$ such that at
each prime $r\mid R$ with $i$ marks strictly before it,
$$
       \log r\le\log P_i+C(i+1)^2 A,\qquad
       A=1+e+\log J+\log t+X_0.                                           \tag{14}
$$
For precision, for trial $t$ the local fraction passing at this stage
is $a_r=\gcd(h_r,tJ^2P_i)/h_r$. This is necessary even at the next mark
since the order modulo $r$ has prime factors strictly below $r$.
Among possible next endpoints at most $(e+1)tJ^2 2^i$ have $a_r=1$.
At other endpoints the sum of probabilities of passing through the
endpoint is at most one by telescoping the successive products.
For $a_r\le1/T$ it is at most $1/(T-1)$ for $T>1$. The sum of passing
probabilities of all possible prefixes of length $i$ is thus at most
$H_i=\prod_{j<i}(1+(e+1)tJ^2 2^j)$. The union bound with
$T=1+\exp(x)(1+t)^2(i+1)^2 H_i$ over all $i,t$ costs $O(e^{-x})$,
also allowing any trial in the tail as the endpoint.
Use the resulting threshold for the actual path and
$r\le1+2^{1+e}tJ^2P_i T$ to obtain (14).

Let $b$ be the number of marks up to $Y$. At a mark, (14) gives
$\log P_{i+1}\le2\log P_i+C(i+1)^2 A$.
Start this recurrence at $i=b$, using the deterministic bound
$\log P_b\le b\log Y$. Since $\gamma\mid J^2P_s$ and (14) applies
also to $r_*$, this gives
$$
  \frac{\log(2\gamma r_*)+\log J+\log t}{2^s}
       \ll \frac{b\log Y+(b+1)^2 A}{2^b}.                                 \tag{15}
$$
Here $\sum_{i\ge b}(i+1)^2/2^i\ll(b+1)^2/2^b$.
Starting instead at zero always gives the bound $O(A)$ on the left.
By (11)–(12) the quantity to average, apart from $BM/l$, is bounded
by the left side of (15) divided by $J^{1/4}2^e t$.

Suppose $k$ is large. If any of $J,2^e,t$ exceeds $k^{1/8}$, the
bound starting at zero gives $O(k^{-1/64}(1+X_0))$, absorbing each
logarithm in half the corresponding denominator power. If
$2^b\ge k^{1/4}$, (15) gives $O(k^{-1/8}(1+\log Y)(1+X_0))$.

On the remaining event, fix trial values of $t$ and the set of $b$
small marks. Every one of the $k$ local orders must divide the *same*
$T=tJ^2P_b$, since marks above $Y$ cannot divide any of these orders.
At most
$$
                 (e+1)\tau(T)\le(e+1)tJ^2 2^b
                          \le (1+\log_2 k) k^{5/8}< k/2
$$
of their group sizes $h_r$ can divide $T$ for large $k$. At all
other primes the chance of passing is at most $1/2$, independently
for this fixed trial. There are at most
$k^{1/8}\sum_{i\le(\log_2 k)/4}\binom{k}{i}=\exp(O(\log^2 k))$
trials, giving probability $\ll\exp(-c k)$ for the remaining event.
Cauchy–Schwarz and $\mathbb E(1+X_0)^2\ll1$ handle its contribution
using the bound starting at zero. This proves (13), with small $k$
covered by increasing the constant. No independence between $b,t,X_0$
is assumed.

### 7.3. Summing by the largest missing prime

The term $u=1$ costs $O(Bm/L)$ by (13). For $u>1$ group by
$Y/2<P^+(u)\le Y$ with $Y$ dyadic, and let $K$ count primes of
**the original root** $m$ up to $Y$. The contribution in units
$Bm/L$ is bounded using the weights $1/u$ from $M=m/u$.
Each eligible $u$ is a product of entire prime powers of $m$ supported
up to $Y$. Their unrestricted reciprocal sum is at most
$\prod_{r\le Y}(1+1/r)\ll\log(2Y)$ over primes by Mertens' bound.

* If $K<\sqrt Y$, select the largest missing prime first.
  The reciprocal sum in this group is at most
  $(2K/Y)\prod_{r\le Y}(1+1/r)\ll Y^{-1/2}\log(2Y)$.
* For $K\ge\sqrt Y$, omissions with $\omega(u)>K/2$ cost at most
  $2^{-K/2}\prod_{r\le Y}(1+2/r)\ll 2^{-K/2}\log^2(2Y)$.
  Otherwise $k=K-\omega(u)\ge K/2$, so (13) bounds the group by
  $O(Y^{-1/128}\log^2(2Y))$.

Thus each group costs $O(Y^{-1/256})$ in these units.
The sum is bounded, and its tail for $Y>Z$ is $O(Z^{-1/256})$.
The errors $M^{1-\delta}$ sum to $O(\sqrt B\,m^{1-\delta})$
after shrinking $\delta$ below one. This is negligible even for the tail
since $Z^{1/256}\le B^{1/512}$ when $Z\le\sqrt B$.
Restore primes of $m$ at cost $L$ under the same bounds. For
$Z>\sqrt B$ the tail is empty. This proves (10) and the tail claim.

### 7.4. A family beyond the logarithmic cutoff

For any fixed $0<\sigma<1/512$ take $B=L^{1+\sigma}$ and
$Z=\sqrt L$. Restrict $\mathcal D$ to conductors missing a prime
$r>Z$ of $m$. The estimate is now $O(m L^{\sigma-1/512})=o(m)$.
Under the same RH and quadratic GRH hypotheses the first-band argument
in §6 preserves every squareclass relation on this family above $n$.
In particular when $\sqrt L<r\le L^{(1+\sigma)/2}$ and $r\parallel m$
the conductor $n/r^2$ is included, even though $r^2>L$. The assertion
does not extend this cutoff to conductors retaining all primes.
No estimate on the order above $n$ is needed for this conclusion.

The gain over the cited revision of #1002 concerns a union of odd
supports. A single nonzero coordinate surviving the complementary
product is still required for the conjecture.

## Reproduction

Lean 4.36.0 and the pinned Mathlib, CPython 3.12.16.

~~~sh
lake exe cache get
lake build Yamamura.Research.OmittedOrders
python3 Yamamura/Research/check_omitted_orders.py
python3 -m unittest discover -s tests
python3 scripts/generate_status.py
python3 scripts/verify.py --report .lake/omitted.json
~~~

The integer check enumerates all odd local orders at the nine primes
listed in the script, with $1\le u\le256$. It finds 192 tuples and
3,686 pairs with nontrivial loss. It also checks the divisibility in §2
for $m=3^2\cdot5\cdot7\cdot11\cdot13$, $d>1$, $n/d\le10000$,
all local base orders dividing $r-1$ and all possible lift depths for
which the projected order is odd. Of 154,624 projections, 80,896 have
even full order and 125,440 give a strict improvement over $n/d$.
This tests the local arithmetic only. The finite checks play no role
in the asymptotic claim.
