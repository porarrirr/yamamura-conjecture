# Large prime factors of periods and the second band on geometric sequences

Mathematical research for [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871#issuecomment-7801219024).
The asymptotic statements are paper candidates. The finite statements in
[FullPeriod](../../Yamamura/Research/FullPeriod.lean),
[FullPeriodWindow](../../Yamamura/Research/FullPeriodWindow.lean) and
[FullPeriodWitness](../../Yamamura/Research/FullPeriodWitness.lean)
are identified below. No analytic assumption has been added as a Lean axiom.

## 1. Claim and comparison

Fix an odd integer $b>1$, $4/5\le\alpha<1$, $0<\delta<\alpha$ and
$\epsilon>0$. Let $H$ be a sufficiently large integer, $u\ge0$ an integer,
and $c$ any odd positive integer with $\omega(c)\le H^{\alpha-\delta}$.
Here $\omega$ counts distinct prime factors. Put
$$
 m_t=cb^t,\qquad n_t=m_t^2,\qquad u<t\le u+H,\qquad P=H^\alpha.
$$
Subject to the external inputs in §2, the following bounds are uniform in $u,c$.

* Outside $O_{b,\alpha,\delta,\epsilon}(H^{\alpha+\epsilon})$ indices there
  are $\gg_{b,\alpha,\delta,\epsilon}P/(\log P)^2$ distinct primes
  $p\in(P,2P]$ satisfying
  $2p^e\le n_t<3p^e$ for some $e\ge1$ and
  $(3(2^{n_t}+1)/p)=-1$, with the parentheses denoting the Legendre symbol.
  Each such prime gives nonsquareness and the symmetric group for
  $(m_t p^a)^2$ at **every** $a\ge0$ by
  [Detects.tower](../../Yamamura/Research/OddSquareCriterion.lean).
  In particular the same exceptional bound applies to residual roots.
* For any prescribed rational squareclass at most
  $O_{b,\alpha,\delta,\epsilon}(H^{\alpha+\epsilon})$ of the discriminants
  lie in that class. The constant is independent of the class. The
  exceptional set may depend on it.

For fixed $b,c$ take $\alpha=4/5$. Compared with
[#984](https://github.com/porarrirr/yamamura-conjecture/blob/5445f8098ea357bbad0ae26e9f684bfe47e6cd24/research/strategies/geometric-band-power-saving.md)
this replaces $197/200$ by $4/5+\epsilon$ and permits nearly $H^{4/5}$
prime factors of $c$. The analytic inputs differ. We use a large prime
factor $r$ of $p-1$, keep the entire period as an affine function of
$p$ for each pair of small parameters, and separate the constant and
nonconstant Fourier terms of the **band weight**. This last step allows
period products well above $H$, where direct completion over the joint
period loses a power.

The [supplement](geometric-variable-factors.md) gives a separate bound
$O_b(H^{89/90})$ for **unrestricted** $c$, using the fixed-sign prime
supply from #1013 and a variable number of factors.

There is a further simultaneous result in §7 for $J$ upper conductors and
the full product. Section 7.1 treats cancellation against prescribed blocks
of earlier conductors. None of these bounds resolves all the individual exceptions,
even at $b=3,c=1$.

## 2. External inputs and choice of primes

Use these two distribution estimates.

1. For fixed $0<\eta<1/100$, a positive proportion of the primes in
   $(P,2P]$ have a prime factor $r>P^{1-\eta}$ of $p-1$. This follows
   from [The Poisson–Dirichlet law for prime predecessors, Theorem 1.1](https://github.com/openai/math/blob/main/preprints/The-Poisson-Dirichlet-Law-for-Prime-Predecessors-September-24-2026/paper.pdf).
   The largest part exceeds $1-\eta/2$ with positive probability, for
   instance by the uniform first size-biased part. Use a continuity
   point above $1-\eta$ with positive tail and subtract the counts up
   to $2P$ and $P$ at that same threshold.
2. Write $g=b^2$. Outside $o(P/\log P)$ primes in that interval,
   $\operatorname{ord}^*(g,p-1)>P^{1-\eta}$, where the order is
   taken on the largest divisor of $p-1$ coprime to $g$. This is
   [Kurlberg–Pomerance, Theorem 2(3)](https://arxiv.org/pdf/math/0405120#page=3).
   We explicitly use the GRH hypothesis in that theorem, including for
   Kummer fields. The [external Dedekind ERH manuscript](https://github.com/openai/math/tree/main/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026)
   states the required zero location. The local audit does not check
   this input or the deduction of the order estimate. A Dirichlet-only
   hypothesis would require a separate bridge.

We will also use the [multiplicative Weil bound, Theorem 3.7](https://people.cs.uchicago.edu/~laci/papers/span1.pdf#page=14)
and [van der Corput's second derivative estimate, Theorem 2.2](https://assets.cambridge.org/97805213/39278/excerpt/9780521339278_excerpt.pdf#page=8).
No independence of the characters for different primes is assumed.

Take $\eta$ sufficiently small depending on $\epsilon,\alpha,\delta$.
Implicit constants may depend on these fixed parameters and $b$.
Write $p-1=kr$ for the primes retained by 1 and 2. Then
$k\le 2P^\eta<r$ and $r\nmid b$. Remove the primes with $r\mid c$,
at cost at most $2P^\eta\omega(c)=o(P/\log P)$ for $\alpha\eta<\delta$.
Remove also those with $2^k=1\bmod p$. The logarithm of
$\prod_{k\le 2P^\eta}(2^k-1)$ is $O(P^{2\eta})$. Thus the remaining
set $\mathcal P$ has size $\asymp P/\log P$ and $r\mid\operatorname{ord}_p(2)$.
We need no estimate for the distribution of the order of 2 on the
small cofactor.

Let $v=\varphi(k)$ and put
$$
 l=\operatorname{ord}_r(g^v),\qquad T_p=vl,\qquad
 j=(r-1)/l,\qquad
 T_p=\frac{\varphi(k)}{k j}(p-1-k).                                    \tag{1}
$$
The order in 2 divides $T_p$, since $g^{T_p}$ is 1 both modulo $r$
and on the part of $k$ coprime to $g$. Hence
$P^{1-\eta}<T_p\le p-1$ and $j\le 2P^\eta$.
At most $4P^{2\eta}$ primes have the same period. Indeed $T_p,k,j$
determine $r$ and then $p$, as proved by **period_fibre**.
The period need not be minimal.

## 3. Individual Fourier coefficients

For the main assertion use $D=1,\ \mathcal D=\{1\}$. To allow §7
we give the calculation for any fixed choice on the interval of
an odd $D\le P^\beta$, $0\le\beta\le1/16$, and any nonempty subset
$\mathcal D$ of the divisors of $D$. Assume $D\mid n_t$ for all
large $t$. After discarding $O_b(\log P)$ initial positive indices
we have $D\mid n_t$, and $x_t=n_t/D$ is periodic modulo $k$ with
period $v$. Indeed each prime power of $D$ or $k$ supported on $b$
is handled once $b^{2t}$ contains the required powers in their product.
The other prime powers of $D$ already divide $c^2$, and $g^v$ is
1 modulo the other prime powers of $k$. The cutoff is uniform in $u,c$.
Modulo $r$, $x_t$ is a unit with ratio $g$. Let
$$
 F_p(t)=\chi_p\left(\prod_{d\in\mathcal D}3(1+2^{d x_t})\right)
$$
where $\chi_p$ is the quadratic character. This is periodic with
period $T_p$ after the cutoff. Extend it periodically to all integers.
Every value has modulus 1. The $r$-component of $2^{d x_t}$ has
order $r$ whereas $-1$ has order two.

Write $e(z)=\exp(2\pi i z)$ and
$F_p(t)=\sum_{a\bmod T_p} C_p(a)e(at/T_p)$. We claim
$$
  \sum_a|C_p(a)|^2=1,\qquad
  \max_a |C_p(a)|\le P^{-\nu/2+3\eta/2+o(1)},
  \qquad \nu=1/4-\beta/2.                                               \tag{2}
$$
The first equality is Parseval. To prove the second, split a complete
period into classes modulo $v$. On a class,
$2^{x_t}=A\xi^{x_t}$ with $A^k=1$ fixed and $\xi$ of order $r$ in
$\mathbb F_p^\times$, by CRT. The exponents modulo $r$ run over one
coset of $\langle g^v\rangle$ in $\mathbb F_r^\times$. The Fourier
weight on that coset is a constant times a character, which extends
to the ambient cyclic group. Expand the coset indicator by the $j$
characters of the quotient. Thus the normalized sum is bounded by $j$
times the maximum over all multiplicative characters $\psi$ of
$$
 \left|\frac1{r-1}\sum_{y\bmod r}\psi(y) f(y)\right|,\qquad
 f(y)=\chi_p\left(\prod_{d\in\mathcal D}3(1+(A\xi^y)^d)\right),
$$
where $\psi(0)=0$ even for the principal character.

Here we use the multiplier argument of #984 §4. Take as multipliers
the $s=P^{\nu+o(1)}$ primes in $(P^\nu,2P^\nu]$ coprime to $(p-1)D$.
For two distinct such primes $i,h$ we have
$$
 \left|\sum_{y\bmod r} f(iy) f(hy)\right|
 \ll P^{\nu+\beta+1/2+o(1)}=:W_0
$$
with the implicit constant included in $W_0$. In fact substitute
$X=Y^k$ for $\xi^y$, with $Y\in\mathbb F_p^\times$ and multiplicity $k$.
Before substitution choose $\gamma^i=A^{-1}$ in the $k$-th roots of
unity and a primitive $2d_* i$-th root $\zeta$ for $d_*=\max\mathcal D$.
At $X=\gamma\zeta$ exactly the $d_*$ term on the $i$ side vanishes,
simply. On the other side $AX^h$ has order divisible by $i$ since
$i\nmid k h D$. This simple root stays simple after the substitution.
The polynomial has degree $k(i+h)\sum_{d\in\mathcal D}d$ after
substitution, so Weil and division by $k$ give the bound, since
$\tau(D)=P^{o(1)}$.

Changing variables by each multiplier and applying Cauchy–Schwarz over
the full ring gives
$s^2|\sum_y\psi(y) f(y)|^2\le rs(r+sW_0)$.
The diagonal uses $|f|\le1$. Now $W_0/r\ll P^{-\nu+\eta+o(1)}$,
which proves (2) including the loss $j$.

## 4. The unshifted frequency grid

We use the following elementary inequality throughout. For a finite list
of frequencies $\theta_i$ modulo one, suppose every arc of length $1/H$
contains at most $B$ entries with multiplicity. For any interval $I$ of
at most $H$ consecutive integers,
$$
 \frac1H\sum_{t\in I}\left|\sum_i z_i e(t\theta_i)\right|^2
 \ll B\log(2H)\sum_i |z_i|^2.                                           \tag{3}
$$
On expanding, the absolute normalized kernel is at most
$\min(1,1/(2H\|\theta_i-\theta_j\|))$, using 1 at coincidence.
Its row sums are $O(B\log(2H))$ by unit bins in the scaled distance.
Use $2|z_i z_j|\le |z_i|^2+|z_j|^2$.

Consider $\sum_p z_p F_p(t)$ with any $|z_p|\le1$. Collect equal
frequencies $a/T_p$ and group them by reduced denominator $d$, using
$d=1$ at zero frequency. Let $N_d=\#\{p\in\mathcal P:d\mid T_p\}$,
$M$ the maximum period multiplicity and $X=\lfloor2P\rfloor$.
The finite results **multiples**, **gcd_sum**, **rational_collisions**
and **large_denominator** give
$$
 dN_d\le MX,\qquad
 \sum_{d\ge1}\varphi(d)N_d^2
 =\sum_{p,p'\in\mathcal P}\gcd(T_p,T_{p'})
 \le |\mathcal P|MX\max_p\tau(T_p).
$$
For the equality sum the totients of the divisors of each gcd. For the
inequality group one row by its gcd with the fixed period. A divisor
$d$ costs at most $dM\lfloor X/d\rfloor$. This includes the diagonal.

* For $d\le\sqrt H$, distinct reduced fractions have circular spacing
  at least $1/H$. By (2) their total squared coefficient mass is
  $\le P^{-\nu+3\eta+o(1)}\sum_d\varphi(d)N_d^2
  \ll P^{2-\nu+5\eta+o(1)}$. Apply (3) with $B\le2$.
* In a dyadic block $Y<d\le2Y$ with $\sqrt H\le Y\le2P$ the spacing
  after collection is at least $1/(4Y^2)$. Each fraction had at most
  $MX/Y$ copies. Cauchy–Schwarz and the first part of (2) bound
  the collected mass by $(MX/Y)|\mathcal P|$. Applying (3) costs
  an additional $O((1+Y^2/H)\log(2H))$. The resulting bound is
  $\ll P^{2+2\eta+o(1)}(H^{-1/2}+P/H)$.

Combine the blocks by the triangle inequality for the normalized
$L^2(I)$ norm. The logarithmic losses fit in $P^{o(1)}$. This proves
$$
 \frac1H\sum_{t\in I}\left|\sum_p z_p F_p(t)\right|^2
 \ll P^{2+5\eta+o(1)}(P^{-\nu}+P/H).                                   \tag{4}
$$
Applying the small-denominator estimate to the entire grid would
introduce the loss $P^2/H$ at the wrong place.

## 5. The shifted frequencies

For $0<|h|\le P^\eta$ consider the list
$$
 \frac a{T_p}+\frac{h\log g}{\log p},\qquad 0\le a<T_p,\quad p\in\mathcal P.
$$
Uniformly in the centre $\theta$, an arc of length $1/H$ contains
$\ll P^{2\eta}P^2/H$ entries. In fact it contains at most one per
prime for large $H$. By (1) we may fix $k,j$ at cost $O(P^{2\eta})$.
Necessary for membership is
$$
 \|\Psi(p)\|\le 2P/H,\qquad
 \Psi(x)=\frac{\varphi(k)}{kj}(x-1-k)
                \left(\theta-\frac{h\log g}{\log x}\right).                \tag{5}
$$
Count **all integers** in $(P,2P]$ satisfying (5), keeping $k,j$ fixed.
The linear term disappears on differentiating twice. The second derivative
of $(x-a)/\log x$ is
$$
 -\frac{1+a/x-2(1-a/x)/\log x}{x(\log x)^2}.
$$
Thus $|\Psi''|\asymp_b \lambda=|h|\varphi(k)/(kj P(\log P)^2)$
on the whole interval, with
$P^{-1-2\eta+o(1)}\ll\lambda\ll P^{-1+\eta}$.

Put $N=\lfloor H/(32P)\rfloor$. It tends to infinity and is
$\le P^{1/4}$ because $\alpha\ge4/5$. For $1\le s<N$ the
second derivative test gives
$$
 \left|\sum_{P<x\le2P} e(s\Psi(x))\right|
 \ll_b P\sqrt{s\lambda}+(s\lambda)^{-1/2}
 \ll_b P^{5/8+\eta+o(1)}.
$$
The estimate holds for negative $s$ by conjugation. In
**arc_count**, take $x_i$ to be $2\pi\Psi(i)$ reduced to $[-\pi,\pi]$,
$S$ the full integer interval and $E$ the integers passing (5).
Then $N|x_i|\le\pi/3$ on $E$. The theorem proves
$$
 |E|(N/2)^2\le N(|S|+NW)
$$
given an upper bound $W$ for the off-diagonal cosine sums. This follows
by expanding the squared modulus of the sum of the first $N$ exponentials.
The cosine sum of those terms is at least $N/2$ on $E$. With the above
choice of $W$ we get $|E|\ll P^2/H$, since $P^2/H\ge P^{3/4}$.
This proves the occupancy bound. The derivative estimate itself is external.

Apply (3) directly to this list, without collecting frequencies.
The squared coefficient mass for coefficients $z_p C_p(a)$ is at most
$|\mathcal P|$ by Parseval. Hence for each such $h$,
$$
 \frac1H\sum_{t\in I}\left|\sum_p z_p F_p(t)e(th\log g/\log p)\right|^2
 \ll P^{2+2\eta+o(1)}P/H.                                               \tag{6}
$$
The same statement holds with every $F_p$ replaced by 1, using only
$a=0$. This is the reason that increasing the prime scale does not
require a hypothesis on simultaneous rational approximations to logarithms.

## 6. Locating the primes and using the signs

Fix $0\le\rho\le1$ smooth, nonzero and compactly supported inside
$(\log2,\log3)$. Put
$$
 w_p(t)=\sum_{e\in\mathbb Z}\rho(\log(c^2)+t\log g-e\log p),
 \qquad \mu=\sum_{p\in\mathcal P}\frac{\int\rho}{\log p}
      \asymp P/(\log P)^2 .
$$
On the remaining interval $I$ after the initial cutoff, $0\le w_p\le1$,
and positive weight implies a second-band prime power with $e\ge1$.
Its frequency-$h$ coefficient in the periodized variable has modulus
$\ll_A (\log p)^{-1}(1+|h|/\log p)^{-A}$ for every fixed $A$, by
integration by parts. The phase from $\log(c^2)$ has modulus 1.
Take $A$ sufficiently large in terms of $\eta$ to discard $|h|>P^\eta$
at uniform cost $O(P^{-2})$ per prime. The sum over $h$ of the suprema
of these bounds over $p$ is bounded.

For any fixed signs $\sigma_p$ use (4) for $h=0$, (6) for the other
frequencies and the triangle inequality in normalized $L^2$. The
unsigned sum after subtracting $\mu$ has no constant weight term. Thus
$$
 \frac1H\sum_{t\in I}\left(
   \left|\sum_p w_p(t)-\mu\right|^2+
   \left|\sum_p w_p(t)\sigma_p F_p(t)\right|^2\right)
 \ll P^{2+5\eta+o(1)}(P^{-\nu}+P/H).                                   \tag{7}
$$
Outside $O(P^{5\eta+o(1)}(H P^{-\nu}+P))$ indices each sign occurs
with weight at least $\mu/4$. Indeed if the negative count is at most
$\mu/4$, and the displayed sums inside the absolute values are $-x,y$,
then $x+y\ge\mu/2$, so $8(x^2+y^2)\ge\mu^2$. Reverse the signs for
the other count. The same reasoning works directly for a small total
weight of either sign.

For $D=1$ take $\sigma_p=1$. The finite **weight_gap** and
**few_witnesses** use exactly the two unnormalized moment bounds,
with $f=w_p F_p$. They bound the number of indices with at most
$\mu/4$ primes in the set satisfying **Works**, which includes
the actual nonsquare and Galois statements for the whole tower.
Since $\nu=1/4$, $H P^{-\nu}\le P$ and we can take $5\alpha\eta<\epsilon$.
This proves the first assertion of §1 under the stated inputs.

For odd $s>1$ dividing $n=n_t$ write
$$
 R_d=\operatorname{Res}(\Phi_d,L_n F_n),\quad
 V_s=\prod_{1<d\mid s} R_d,\qquad L_n=\operatorname{lcm}(1,\ldots,n).
$$
Here $F_n$ is the original truncated logarithm with constant term 1.
In the second band $L_n F_n$ reduces to a nonzero scalar times
$(X(X+2))^{p^e}$. The resultant against $1+\cdots+X^{s-1}$ has squareclass
$(2^s+1)/3$ modulo $p$ whenever nonzero, by multiplicativity,
even degree $s-1$, and evaluation at $0,-2$. This works also when
$p\mid s$. See [the reduction](../../Yamamura/Research/SecondBandCoefficients.lean)
and [the conductor identity](../../Yamamura/Research/TruncatedLogConductorProduct.lean).
In particular $V_n$ has the rational discriminant squareclass.
If it has prescribed squarefree representative $z$, then $V_n=z y^2$
for an integer $y$. At positive weight $p\nmid V_n$ by §3. Taking
$\sigma_p=(z/p)$ when nonzero and 1 otherwise forces all active twisted
signs positive. Equation (7) gives the second assertion.

## 7. All patterns on the upper factors and the full product

Fix $b,c$ and a prime $q\mid b$. Take $\alpha=4/5$,
$J=\lfloor(\log H)/(20\log q)\rfloor$ and
$D=q^J\operatorname{rad}(bc)/q$. For large $H$, $D\le C_{b,c}H^{1/20}$.
In §3 use $\beta=1/16$ with a fixed multiplicative constant allowed
in $D\le C_{b,c}P^{1/16}$. The proof is unchanged since the constant
only multiplies the polynomial degree bound. Take the initial cutoff
large enough that $D\mid n_t$, $n_t/D>1$ and $q^J\mid n_t$.

Except on $O_{b,c}(H^{89/100})$ indices, **every** assignment of
$J+1$ signs to
$$
 V_{n_t},\quad R_{n_t},\quad R_{n_t/q},\quad\ldots,\quad R_{n_t/q^{J-1}}
$$
occurs as the tuple of Legendre symbols at
$\gg_{b,c}2^{-J}P/(\log P)^2$ distinct second-band primes in $(P,2P]$.
In particular these actual integers are independent in rational
squareclasses. This also separates the full product from arbitrary
products of the indicated factors, including the empty product.

Indeed all $V_{d n_t/D}$ for $d\mid D$ are nonzero at positive weight.
Multiplicative Möbius inversion writes the class of each $R_{n_t/q^a}$
as the product of $V_{n_t/(q^a e)}$ for $e\mid\operatorname{rad}(n_t/q^a)$.
Here $q^a e\mid D$. In a nonempty choice of factors take the largest
selected $a$. The term with denominator $q^{a+1}$ occurs exactly once,
even if $V_{n_t}$ is also selected. The singleton $V_{n_t}$ is itself
a nonempty selection of cumulative products. Thus every nontrivial
product of the signs being tested is exactly one of the functions
$F_p$ of §3 on the active primes. Its set $\mathcal D$ is fixed over
the remaining interval since the radical is constant there.

Put $K=2^{J+1}$. Let $S_A(t)$ be the weighted prime sum of the product
for a subset $A$, with $S_\varnothing(t)=\sum w_p(t)$. If the total
weight of any sign pattern is less than $\mu/(2K)$, expansion of its
indicator gives
$$
 \mu/2\le |S_\varnothing(t)-\mu|+\sum_{A\ne\varnothing}|S_A(t)|.
$$
Cauchy–Schwarz and (7) bound the count of such indices by
$$
 \ll K^2 P^{5\eta+o(1)}(H P^{-7/32}+P)
 \ll H^{33/40+(\log 2)/(10\log q)+4\eta+o(1)}.
$$
The exponent is below $0.89$ even at $q=3$ for $\eta$ sufficiently small.
A pattern with exactly one negative entry detects any proposed nonempty
square relation containing that entry. This argument uses no claim about
the support of the valuation rows above $n_t$. For an exceptional
index the first remaining question is whether the odd valuations of the
omitted factors cancel those of the displayed upper factors.

### 7.1. Separation from blocks of earlier conductors

There is a further conclusion about cancellation. Write $n_u=c^2b^{2u}$.
Choose in advance any $L$ subsets $B_i$ of the nontrivial divisors of
$n_u$, and put
$$
 Q_i(t)=\prod_{d\in B_i} R_d(n_t),
$$
where the argument emphasizes that the resultants use the **current**
polynomial $L_{n_t}F_{n_t}$. There is no restriction on the number or
size of divisors in a block. Blocks may overlap. They must stay fixed as
$t$ runs across the interval.

* In §1 with $\alpha=4/5$ take $L\le (\log_2 H)/10$. Outside
  $O(H^{9/10+\epsilon})$ indices the class of $V_{n_t}$ lies outside
  the span of the $Q_i(t)$ in $\mathbb Q^\times/\mathbb Q^{\times 2}$,
  uniformly in the choice of the blocks. With just one block the bound
  is $O(H^{4/5+\epsilon})$. For instance take all nontrivial divisors of
  $n_u$ in that block. Then **the product of just the new conductors**
  $d\mid n_t$, $d\nmid n_u$, is nonsquare outside this latter set.
* Under the fixed $b,c$ assumptions of §7, take $L\le(\log_3 H)/20$.
  Outside $O_{b,c}(H^{89/100})$ indices the $J+1$ displayed classes
  are independent **modulo** the span of the $Q_i(t)$.
  The same exceptional bound allows the simultaneous pattern conclusion
  of §7 as well.

To see this, on every active prime the second-band reduction gives
$$
 \chi_p(R_d(n_t))=\chi_p(\Phi_d(-2))\quad (1<d\mid n_t).
$$
Indeed $\varphi(d)$ is even, $\Phi_d(0)=1$, and $p^e$ is odd.
Moreover $p$ cannot divide $\Phi_d(-2)$ since $r\mid\operatorname{ord}_p(2)$
and $r\nmid n_t$, whereas vanishing would imply $2^{2d}=1\bmod p$.
Thus for any product of the $Q_i(t)$ its sign at active primes is a
**fixed** twist $\sigma_p$ in (7), even if $u$ or $c$ is large.
For the first assertion apply §6 to $V_{n_t}$ with each of the at most
$2^L$ twists. A negative twisted sign rules out the corresponding equality
of squareclasses. For the second assertion use (7) for each nonempty
selection from the $J+1$ moving classes, with each twist. The number
of exceptional indices is
$$
 \ll 2^{J+1+L} H^{33/40+4\eta+o(1)}
 \ll H^{33/40+(\log 2)/(10\log 3)+4\eta+o(1)} .
$$
This again suffices for $\eta$ sufficiently small. We pay for individual
relations here, whereas all patterns in §7 used the squared number of
patterns. There is no assertion that the earlier blocks themselves are
independent. In particular, blocks chosen after seeing each individual
$t$ are outside these quantifiers. The bounds also do not preclude
cancellation by the remaining moving conductors at an exceptional $t$.

This argument can be combined with the
[low prime-power rank argument of #284](https://github.com/porarrirr/yamamura-conjecture/pull/284)
when the earlier blocks are already known to be independent. It does not
use that argument as an input. Compare [#739](https://github.com/porarrirr/yamamura-conjecture/pull/739)
and [#740](https://github.com/porarrirr/yamamura-conjecture/pull/740), where
the base prime varies and the exponent is fixed.

## 8. Finite checks and limits

Run with Lean and Mathlib 4.36.0, CPython 3.12.16 and SymPy 1.14.0.

~~~sh
lake exe cache get
lake build Yamamura.Research.FullPeriod Yamamura.Research.FullPeriodWindow Yamamura.Research.FullPeriodWitness
python3 Yamamura/Research/check_full_period.py
python3 -m unittest discover -s tests
python3 scripts/generate_status.py --check
python3 scripts/verify.py --report .lake/full-period.json
~~~

[The integer check](../../Yamamura/Research/check_full_period.py)
takes each $p\in(P,2P]$ with largest prime factor $r$ of $p-1$
satisfying $r^5>P^3$, $k<r$, $r\nmid bc$, $2^k\ne1\bmod p$ and
$j^5\le P^2$. These relaxed finite cutoffs exercise nonempty sets and
period collisions. They are separate from the asymptotic choice of $\eta$.
It checks the period throughout one cycle from $t_0=\operatorname{bits}(2P)$,
the injective code, the two counts of rational coincidences, and all
multiplicity bounds. It also compares direct and period-reduced exponents
modulo $p-1$ at every active prime for $t_0\le t<t_0+H$, using the whole
second band. A miss records the absence of a detector in this sample.

| $P$ | $H$ | $b,c$ | primes | max period multiplicity | coincidences | active | negative | misses |
|---:|---:|:---|---:|---:|---:|---:|---:|---:|
|128|430|3,1|10|2|935|334|157|296|
|128|430|5,21|10|2|897|331|173|276|
|128|430|7,11|8|2|437|279|157|294|
|512|2436|3,1|30|3|9115|4463|2172|977|
|512|2436|5,21|31|2|9078|4649|2284|926|
|512|2436|7,11|28|2|8476|4079|2037|1038|
|1024|5792|3,1|55|3|31985|17661|8913|1206|
|1024|5792|5,21|57|2|35162|18196|9024|1192|
|1024|5792|7,11|57|2|33444|18337|9212|1133|

The rows overlap in their index ranges. No miss is classified as residual.
The calculations do not establish the external estimates, the limiting
exponents or the pattern theorem. No effective starting threshold or
finite reduction of the full problem is asserted.

### Third-quarter degrees with all columns tested

As a separate finite check take $b=q=3$ and the same relaxed prime filter
as above. Here $J$ is specified by hand. Each root is above the finite
prefix in [OddSquareReduction](../../Yamamura/Research/OddSquareReduction.lean),
and $6\cdot 2^k\le n<7\cdot 2^k$ with $k=\lfloor\log_2 n\rfloor-2$.
The table uses all primes in the filter satisfying the band inequality.
A column corresponds to each $d>1$ dividing $n$, a row to each active
prime and a bit to a negative symbol. The patterns count distinct rows
restricted to the full product and the top $J$ factors in §7.

| $m$ | $P$ | $J$ | active | negative for $V_n$ | first negative prime | rank / columns | patterns | multiplicity range |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|
| $3^{16}$ | 65536 | 5 | 502 | 248 | 85199 | 32 / 32 | 64 | 2–14 |
| $35\cdot 3^{14}$ | 131072 | 6 | 1174 | 590 | 210643 | 260 / 260 | 128 | 1–16 |
| $7\cdot 3^{30}$ | 65536 | 5 | 247 | 132 | 94109 | 182 / 182 | 64 | 1–10 |

The script recovers the individual columns by successively removing proper
divisors from the sign of $V_d$, checks each against the direct recursion
for $\Phi_d(-2)$ in $\mathbb F_p$, and performs binary elimination.
All columns are independent over $\mathbb F_2$. Hence for each of these
three degrees **every nonempty subset** of the actual conductors has
nonsquare product over $\mathbb Q$, by the second-band identity in §7.1.
The primes are tests of quadratic characters. Their number and the rank
do not count prime divisors of the discriminant. Each example has a
detector, so none is residual.
