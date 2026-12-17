# Coset averages and the exceptional exponents on a geometric progression

Mathematical proof candidate for [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
[Finite estimates in Lean](../../Yamamura/Research/GeometricCosetMoments.lean) ·
[Exact checks](../../Yamamura/Research/check_geometric_cosets.py).

## 1. Results and assumptions

Fix an odd integer $b>1$, $g=b^2$. Let $u\ge0$ and $H\ge1$ be integers,
$c$ any positive odd integer, $m_t=cb^t$, $n_t=m_t^2$, $u<t\le u+H$.
Write $\omega$ for the number of distinct prime factors.
Use the following two **external inputs** for every sufficiently small
fixed $\eta>0$ as $P\to\infty$.

1. There are $\gg_\eta P/\log P$ primes $P<p\le2P$ with a prime
   $r>P^{1-\eta}$ dividing $p-1$. This is the largest-part consequence
   of [the prime predecessor manuscript, Theorem 1.1](https://github.com/openai/math/blob/main/preprints/The-Poisson-Dirichlet-Law-for-Prime-Predecessors-September-24-2026/paper.pdf).
   Use a continuity point between $1-\eta$ and 1 of positive upper tail
   for the largest normalized part, and difference the counts at $P,2P$.
2. The order of $g$ on the largest divisor of $p-1$ prime to $g$ exceeds
   $P^{1-\eta}$ outside $o_{b,\eta}(P/\log P)$ primes in the same interval.
   We use [Kurlberg–Pomerance, Theorem 2(3)](https://arxiv.org/pdf/math/0405120#page=3)
   with its GRH hypothesis, including the Kummer fields used for the order
   estimate. We do not infer this from Dirichlet GRH alone.

**Theorem.** Fix $3/4\le\alpha<1$, $0<\delta<\alpha$ and $\epsilon>0$.
Suppose $\omega(c)\le H^{\alpha-\delta}$. Uniformly in $c,u$, for all
sufficiently large $H$, all but $O_{b,\alpha,\delta,\epsilon}(H^{\alpha+\epsilon})$
indices have $\gg_{b,\alpha,\delta,\epsilon} H^\alpha/(\log H)^2$ distinct
primes $p\in(H^\alpha,2H^\alpha]$ with
$$
 2p^e\le n_t<3p^e\quad(e\ge1),\qquad
 \left(\frac{3(1+2^{n_t})}{p}\right)=-1 .
$$
These give the nonsquare discriminant and the symmetric group, also for
each root $m_t p^a$ with $a\ge0$, by
[`Detects.tower`](../../Yamamura/Research/OddSquareCriterion.lean).
The same exceptional bound holds for occurrences of any one prescribed
rational discriminant squareclass, uniformly in the class.

In particular for fixed $b,c$ the exponent is $3/4+\epsilon$.
This improves $4/5+\epsilon$ in
[#1012, §§1–6](https://github.com/porarrirr/yamamura-conjecture/blob/2412c7ef9f94d525b60abc3a319d32765fcbbc52/research/strategies/geometric-full-period.md)
under the same inputs, and also applies if the starting point $u$
is arbitrarily large. That paper improved on
[#984](https://github.com/porarrirr/yamamura-conjecture/blob/5445f8098ea357bbad0ae26e9f684bfe47e6cd24/research/strategies/geometric-band-power-saving.md).
For the endpoint $\alpha=3/4$ we require $\omega(c)\le H^{3/4-\delta}$.
We give no improvement for unrestricted $c$. Section 6 below treats
products of the moving upper conductors against blocks of earlier ones.

The difference from #1012 is in the zero Fourier mode of the band weight.
A bound for a single Fourier coefficient charges every numerator at a
small denominator separately. We instead bound **all coefficients whose
denominators divide $d$** by projecting onto cosets. We remove the smallest
denominators in the supremum norm before forming a second moment.
The proof only uses correlations of pairs of translates.

## 2. Periods and moving signs

Put $P=H^\alpha$, $\lambda=1/\alpha-1\in(0,1/3]$. We prove the same
sign count with either sign, arbitrary prescribed twists $\sigma_p=\pm1$,
and the more general test
$$
 F_p(t)=\chi_p\left(\prod_{d'\in\mathcal D}3(1+2^{d' x_t})\right),
 \qquad x_t=n_t/D,\qquad
 D\ll P^\beta,\quad 0\le\beta\le(1-3\lambda)/2.                       \tag{1}
$$
Here $\chi_p$ is the quadratic character, $D$ is a positive odd divisor
of some $c^2g^t$, and $\mathcal D$ is any nonempty subset of its
divisors. Both are fixed on the interval and may depend on $H,c,u$.
The bound is for each choice, with an implied constant also allowed to
depend on the one in $D\ll P^\beta$. The full test is $D=1$.

Take $\eta>0$ sufficiently small depending on $\lambda,\delta,\epsilon$.
As in #1012, keep the primes meeting both inputs and write $p-1=kr$.
Then $k\le 2P^\eta<r$. Discard $r\mid c$, costing at most
$2P^\eta\omega(c)=o(P/\log P)$ when $\alpha\eta<\delta$.
We have $r\nmid bD$. Discard also $2^k=1\bmod p$, costing $O(P^{2\eta})$
by taking the logarithm of $\prod_{k\le2P^\eta}(2^k-1)$.
The remaining set $\mathcal P$ has size $\asymp P/\log P$ and
$r\mid\operatorname{ord}_p 2$.

For each such prime put
$$
 v=\varphi(k),\quad l=\operatorname{ord}_r(g^v),\quad
 j=(r-1)/l,\quad T=T_p=vl=\frac{\varphi(k)}{k j}(p-1-k).
$$
The order in input 2 divides $T$ by reduction to $k$ and $r$,
so $P^{1-\eta}<T\le2P$, $j\le 2P^\eta$. Each period occurs at most
$4P^{2\eta}$ times since $(k,j,T)$ determines $p$.
Discard $O_b(\log H)$ initial **positive** indices if present. Then
$D\mid n_t$ and $x_t$ modulo $k$ has period $v$. Indeed the prime
powers supported on $b$ in $Dk$ divide $g^t$ and Euler's theorem
applies to the rest of $k$. Modulo $r$, $x_t$ is a unit with ratio $g$.
Consequently $F_p$ has period $T$ on this tail. Extend it periodically
for Fourier analysis. Each factor in (1) is nonzero modulo $p$ because
the order of $2^{d'x_t}$ is divisible by $r$. The same reasoning gives
$p\nmid 2^s+1$ for every $s\mid n_t$.

On any one class modulo $v$ write $2^{x_t}=A\xi^{x_t}$ in
$\mathbb F_p^\times$, where $A^k=1$ is constant on the class and $\xi$
has order $r$. This is the factorization of 2 in the subgroups of
orders $k$ and $r$, raised to $x_t$. Use
$$
 G=\mathbb F_r^\times,\qquad
 f(y)=\chi_p\left(\prod_{d'\in\mathcal D}3(1+(A\xi^y)^{d'})\right).
$$
The cyclic sequence on this class runs once over a coset of
$B=\langle g^v\rangle\le G$ of index $j$.

## 3. A projection bound at every divisor of a period

For a divisor $d\mid T$ let $\Pi_d$ average a $T$-periodic function
over classes modulo $d$. Use normalized counting measure over a period.
We claim
$$
 \|\Pi_d F_p\|_2^2 \ll P^{3\eta+o(1)}
          (d P^{-\lambda}+P^{-\lambda/2}),\qquad
 \|\Pi_d F_p\|_\infty^2 \le d\,\|\Pi_d F_p\|_2^2 .                      \tag{2}
$$
The second inequality holds for any $d$-periodic function by counting its
$d$ values. The first one uses the actual harmonic second-band test.

**Finite group estimate.** For a subgroup $K\le G$ let
$A_K f(y)=|K|^{-1}\sum_{h\in K} f(hy)$. Suppose $s\ge1$ elements
$a_i\in K$ satisfy
$\sum_{y\in G} f(a_i y)f(a_{i'} y)\le W$ for $i\ne i'$, with
$W\ge0$, $|f|\le1$. Then
$$
 \sum_{y\in G}|A_K f(y)|^2\le |G|/s+W,\qquad
 |K|\,|A_K f(x)|^2\le |G|/s+W\quad(x\in G).                          \tag{3}
$$
Indeed the average of $S(y)=\sum_i f(a_i y)$ over $Kx$ equals
$s A_K f(x)$. By Cauchy–Schwarz and translation invariance,
$s^2\sum_y |A_K f(y)|^2\le \sum_y S(y)^2\le s|G|+s^2 W$.
The same mean occurs on all $|K|$ points of $Kx$.
The Lean declarations `translate_energy`, `block_energy` and
`block_point` prove these inequalities before division by $s^2$ and
$|K|^2$. The application below uses the summed estimate, so that the
loss for a single coset is only paid where necessary.

**Choosing the subgroup.** Replace $d$ by $\operatorname{lcm}(d,v)=ve$
where $e=d/\gcd(d,v)$ divides $l$. The mean square can only increase
by Jensen's inequality. Within a fixed class modulo $v$ we are now
averaging on cosets of $K=\langle g^{ve}\rangle\le B$, with
$[G:K]=je$. In fact stepping by $ve$ visits every point of a coset
once over the corresponding $l/e$ terms. Averaging the squared means
over the original class modulo $v$ costs at most $j$ times the average
over all $G$, since the original class visits an entire coset of $B$.
The function $f$ may differ from one such class to the next.

Take all primes $i\in(P^\lambda,2P^\lambda]$ prime to $(p-1)D$.
There are $P^{\lambda+o(1)}$ distinct ones, all less than $r$.
At least $s\ge P^{\lambda+o(1)}/(je)$ belong to one coset of $K$
in $G$. Divide those multipliers by one member $i_0$ modulo $r$ to
obtain $a_i\in K$. In a correlation over $G$ changing variables by
$i_0$ reduces to the original prime multipliers.

**Off-diagonal estimate.** For distinct chosen primes $i,h$ we have
$$
 \left|\sum_{y\in G} f(iy)f(hy)\right|
 \ll P^{1/2+\lambda+\beta+o(1)}=:W                                   \tag{4}
$$
where the implied constant is included in $W$. To check this, add the
term $y=0$ at unit cost, replace $\xi^y$ by $X=Y^k$ for
$Y\in\mathbb F_p^\times$ and divide by $k$. The polynomial in $X$ is,
up to a nonzero constant,
$$
 \prod_{a\in\{i,h\}}\prod_{d'\in\mathcal D} (1+(A X^a)^{d'}).
$$
Let $d_*=\max\mathcal D$, choose $\gamma^i=A^{-1}$ among the $k$th roots
of unity, and let $\zeta$ be a primitive $2d_*i$th root in the algebraic
closure. At $X=\gamma\zeta$, $A X^i$ has order $2d_*$ so only $d_*$
vanishes on that side. The order of $A X^h$ is divisible by $i$,
which does not divide $2D$, so the other side is nonzero. The root is
simple and remains so under the substitution since $p\nmid k i D$.
The [Weil bound, Theorem 3.7](https://people.cs.uchicago.edu/~laci/papers/span1.pdf#page=14)
applies with degree $k(i+h)\sum_{d'\in\mathcal D}d'$.
The divisor bound gives (4) after division by $k$.

Apply (3) and average over the $v$ starting classes to obtain
$$
 \|\Pi_d F_p\|_2^2\le j\left(\frac1s+\frac{W}{r-1}\right)
 \ll P^{2\eta+o(1)}
   (dP^{-\lambda}+P^{\lambda+\beta-1/2}).
$$
Here $\lambda+\beta-1/2\le-\lambda/2$, proving (2) with room to spare.
This bound also holds when only one multiplier is found.

## 4. Splitting the zero mode

Write $e(z)=\exp(2\pi i z)$ when its argument is a real phase.
For frequencies $\theta_i$ modulo 1, with at most $M$ entries counted
with multiplicity per arc of length $1/H$, we use
$$
 \frac1H\sum_{t\in I}\left|\sum_i z_i e(t\theta_i)\right|^2
 \ll M\log(2H)\sum_i |z_i|^2                                         \tag{5}
$$
for any interval $I$ of at most $H$ consecutive indices. Expand and bound
the normalized kernel by $\min(1,(2H\|\theta_i-\theta_j\|)^{-1})$,
using 1 at coincidence. The row sums are $O(M\log(2H))$ by summing
arcs outwards. Use $2|z_i z_j|\le|z_i|^2+|z_j|^2$.

Expand $F_p(t)=\sum_{a\bmod T} C_p(a)e(at/T)$, and let $Q_d F_p$
retain the terms of **exact** reduced denominator $d\mid T$, including
the constant at $d=1$. Orthogonality gives
$\Pi_d=\sum_{h\mid d}Q_h$ and $\|Q_d F_p\|_2^2\le\|\Pi_d F_p\|_2^2$.
Choose $\eta<\lambda/100$, $D_0=P^{\lambda/2-8\eta}$. By (2) and
Möbius inversion, uniformly in $p$,
$$
 \left\|\sum_{\substack{d\mid T\\d\le D_0}} Q_d F_p\right\|_\infty
 \le \tau(T)^2\max_{h\mid T,\ h\le D_0}\|\Pi_h F_p\|_\infty
 \ll P^{-2\eta}.                                                     \tag{6}
$$
Indeed the squared maximum is $\ll P^{-5\eta+o(1)}$.
Write $F_p^>$ for the remaining terms. For arbitrary $|z_p|\le1$,
$$
 \frac1H\sum_{t\in I}\left|\sum_p z_p F_p^>(t)\right|^2
 \ll P^{2-\lambda+13\eta+o(1)}.                                     \tag{7}
$$

To prove (7) collect equal fractions, in dyadic blocks $Y<d\le2Y$
starting at $Y=D_0$ and ending at $Y\le2P$. A given fraction occurs
at most $O(P^{1+2\eta}/Y)$ times by the period multiplicity and
$d\mid T_p$. Cauchy–Schwarz costs this factor in the squared
coefficient mass after collection. Each prime before collection
contributes at most
$$
 \min\{1, P^{3\eta+o(1)}(Y P^{-\lambda}+P^{-\lambda/2})\}
$$
by Parseval, (2) and $\tau(T_p)=P^{o(1)}$, allowing an implicit
constant. Distinct fractions in the block are separated by at least
$1/(4Y^2)$ on the circle. Apply (5) with $M\ll 1+Y^2/H$.
For the 1 term the normalized second moment is at most
$$
 P^{2+5\eta+o(1)}(P^{-\lambda}+P^{-\lambda/2}/Y)
 \le 2P^{2-\lambda+13\eta+o(1)} .
$$
For the $Y^2/H$ term use only Parseval, obtaining
$O(P^{2+2\eta+o(1)}Y/H)$, sufficient since $H=P^{1+\lambda}$.
Summing the norms over the blocks costs a logarithmic factor.

## 5. The nonzero modes and the sign count

Here the spacing argument of #1012 §5 still works at $\lambda=1/3$
if we retain the dependence on $H/P$. We include the endpoint calculation.
For $0<|h|\le P^\eta$ an arc of length $1/H$ contains
$\ll P^{1-\lambda+4\eta+o(1)}$ entries of
$$
 \frac{a}{T_p}+\frac{h\log g}{\log p}\pmod1,\qquad 0\le a<T_p.
$$
There is at most one per prime. Fix $k,j$ at cost $O(P^{2\eta})$.
For a centre $\theta$ count all integers $x\in(P,2P]$ with
$$
 \|\Psi(x)\|\le 2P/H,\qquad
 \Psi(x)=\frac{\varphi(k)}{kj}(x-1-k)
                 \left(\theta-\frac{h\log g}{\log x}\right).
$$
Each prime contributing a frequency is counted. The second derivative
has constant sign and size comparable to
$\Lambda=|h|\varphi(k)/(kjP\log^2 P)$, since the second derivative of
$(x-a)/\log x$ is
$-(1+a/x-2(1-a/x)/\log x)/(x\log^2 x)$.
Thus $P^{-1-2\eta+o(1)}\ll\Lambda\ll_b P^{-1+\eta}$.
For $1\le s<N=\lfloor H/(32P)\rfloor$,
[the second derivative test, Graham–Kolesnik, Theorem 2.2](https://assets.cambridge.org/97805213/39278/excerpt/9780521339278_excerpt.pdf#page=8)
bounds the sum of $e(s\Psi(x))$ by
$$
 O_b(P\sqrt{s\Lambda}+1/\sqrt{s\Lambda})
 \ll P^{(1+\lambda)/2+2\eta+o(1)}
 \le P^{1-\lambda+2\eta+o(1)} .
$$
The last inequality uses $3\lambda\le1$. At a counted point
$|\sum_{a=0}^{N-1}e(a\Psi(x))|\ge N/2$. Sum the square over the full
integer interval and expand. The count is at most a constant times
$P/N$ plus the maximum of the above exponential sums, as required.
With (5) and Parseval this bounds the normalized second moment of
$\sum_p z_p F_p(t)e(th\log g/\log p)$ by
$P^{2-\lambda+4\eta+o(1)}$ up to a constant, also with each $F_p=1$.

Choose a smooth nonnegative function $\rho\le1$ with nonzero integral
supported strictly inside $(\log 2,\log 3)$. Use
$$
 w_p(t)=\sum_{e\in\mathbb Z}\rho(\log(c^2)+t\log g-e\log p),\qquad
 \mu=\sum_{p\in\mathcal P}\frac{\int\rho}{\log p}\asymp P/(\log P)^2.
$$
A further $O_b(\log H)$ positive indices suffice to ensure $e\ge1$
at positive weight. We always have $0\le w_p\le1$.
The Fourier coefficient of the weight at mode $h$ is
$O_A((1+|h|/\log p)^{-A}/\log p)$ by integration by parts. Its phase
depending on $c$ does not affect the bound. Summing the suprema over
$p$ over all modes costs $O(1)$. Take $A$ large enough to make the
tail $|h|>P^\eta$ cost $O(P^{-2})$ per prime, uniformly in $t$.

For the signed weighted sum $\sum_p w_p(t)\sigma_p F_p(t)$, (6)
contributes $o(\mu)$ at mode zero, uniformly. Apply (7) to the rest
of that mode and use the shifted estimates to sum the other modes
by the triangle inequality in normalized $L^2(I)$. Up to a term
$o(\mu)$ uniform in $t$, the signed sum has normalized second moment
$\ll P^{2-\lambda+13\eta+o(1)}$. The same holds for the unsigned
deviation $\sum_p w_p(t)-\mu$, which has no zero mode.
Thus either deviation exceeding $\mu/4$ in absolute value costs at most
$$
 O(H P^{-\lambda+13\eta+o(1)})=O(H^{\alpha+\epsilon})
$$
indices on taking $13\alpha\eta<\epsilon$. At every other index
each sign has total weight at least $\mu/4$. This proves the count
for (1). In particular $D=1$ and $\sigma_p=1$ give the asserted
second-band primes, excluding the
[residual condition](../../Yamamura/Research/OddSquareReduction.lean).

## 6. Which products are separated?

Put $n=n_t$, $A_n=L_n F_n$ with $L_n=\operatorname{lcm}(1,\ldots,n)$ and
$F_n(X)=1+\sum_{a=1}^n X^a/a$. Set
$$
 R_d(n)=\operatorname{Res}(\Phi_d,A_n),\qquad
 V_s(n)=\prod_{d\mid s,\ d>1}R_d(n)\quad(s\mid n).
$$
The conductor products are positive integers by nonvanishing and
conjugate pairing. The [discriminant identity](../../Yamamura/Research/TruncatedLogConductorProduct.lean)
gives $[\operatorname{disc}(F_n)]=[V_n(n)]$ in rational squareclasses
at these odd squares. In the second band $A_n$ reduces modulo $p$
to a unit scalar times $(X(X+2))^{p^e}$. Against a monic $\Phi_d$
we can reduce the resultant even when the degree drops. Since
$\varphi(d)$ is even and $\Phi_d(0)=1$, for $1<d\mid n$ this yields
$$
 \chi_p(R_d(n))=\chi_p(\Phi_d(-2)),\qquad
 \chi_p(V_s(n))=\chi_p(3(1+2^s)).
$$
Use $\prod_{1<d\mid s}\Phi_d(-2)=(2^s+1)/3$ for the second equality.
All factors are units by §2. These formulas hold also when $p\mid n$.
To test any prescribed squareclass with squarefree representative $z$,
twist by $\chi_p(z)$ if nonzero and by 1 otherwise. If $p\mid z$,
the unit valuation already excludes equality. Otherwise a negative
twisted sign excludes it. This proves the squareclass assertion.

More generally (1) separates $\prod_{d'\in\mathcal D}V_{d'n_t/D}(n_t)$
from any fixed product of the $R_d(n_t)$ with $d>1$ dividing $n_u$.
Use the fixed twist $\prod_d\chi_p(\Phi_d(-2))$ over that product.
These are **current-degree** resultants. Only the set of earlier
conductors is fixed. The exceptional set may depend on the selection.

**A growing independent set.** Fix $b,c$, a prime $q\mid b$, and
$0<\gamma<1/2$. Put $J=\lfloor\gamma\log H/\log q\rfloor$ and
$\alpha=3/4+\gamma/2$. For any $L$ blocks of nontrivial divisors of
$n_u$ fixed in advance, outside
$$
 O_{b,c,\gamma,\epsilon}\left(2^L H^{3/4+\gamma/2+
                                   \gamma\log 2/\log q+\epsilon}\right)       \tag{8}
$$
indices, the classes of
$$
 V_{n_t}(n_t),\quad R_{n_t}(n_t),\quad R_{n_t/q}(n_t),
                  \ldots,\quad R_{n_t/q^{J-1}}(n_t)
$$
are independent modulo the span of the $L$ block products.
No independence of the blocks is assumed.

Indeed use $D=q^J\operatorname{rad}(bc)/q\ll H^\gamma=P^{\gamma/\alpha}$
in (1). This is the endpoint $\beta=(1-3\lambda)/2$.
Discard the initial $O_{b,c}(\log H)$ positive indices so that
$\operatorname{rad}(n_t/q^a)=\operatorname{rad}(bc)$ for every $a<J$.
Möbius inversion expresses the class of $R_{n_t/q^a}$ as the product of
the classes of $V_{n_t/(q^a h)}$ for $h\mid\operatorname{rad}(bc)$.
All such $q^a h$ divide $D$. At the largest selected $a$, the term with
denominator $q^{a+1}$ occurs exactly once. Thus every nonempty selection
of the displayed classes gives a nonempty $\mathcal D$, independent of
$t$ on the tail. Use (1) separately for each selection and each of the
$2^L$ twists. This proves (8). For example, for $q=3,L=1$ even
$\gamma=1/5$ gives an exponent below $0.977$ before $\epsilon$.
The much larger rank in [#1023](https://github.com/porarrirr/yamamura-conjecture/pull/1023)
is over characteristic zero. Here the relations excluded are modulo two.


## 7. Forcing the odd valuations past the degree

Here $b,c$ are fixed. In addition to the inputs of §1 assume RH and
quadratic Dirichlet GRH. This section is a paper argument.
Write $m=m_t$, $n=m^2$, $k_0=\omega(b)$, $F(p)=\operatorname{ord}_n(p)$
for $p\nmid n$. There is a constant $\kappa>0$ depending on $b,c$
such that for every sufficiently large $t$ and every nonsquare subset
product $V$ of the $R_d(n)$,
$$
 \sum_{\substack{p\nmid n,\ v_p(V)\ {\rm odd}\\
         p F(p)>\kappa m^3/t^{k_0}}}\log p \gg m .                     \tag{9}
$$
The restriction is independent of the subset. If **all** its conductors
have $d>m t^{k_0}/\kappa$, the primes counted in (9) exceed $n$.
This extends the fixed-prime-power case of the order argument
[#998 §2](https://github.com/porarrirr/yamamura-conjecture/blob/6cd241a80c37e0ab42f026aa48ebc5eeff568b1b/research/strategies/lifted-order-sieve.md)
to arbitrary fixed $b,c$ by allowing the implied constant to depend on
their prime factors.

To see this, use the first-band estimate
[#982 §5](https://github.com/porarrirr/yamamura-conjecture/blob/1b4ea3251e5e0e25044f9a55ff6aa57c7a1a4d66/research/strategies/top-odd-order.md)
in the form $\sum_{v_p(V)\ {\rm odd}}\log p\ge c_0m$ with $c_0>0$
absolute. In brief, writing $z>1$ for the squarefree kernel of $V$,
each prime in $(3n/4,9n/10)$ sees $V$ as a square unit since the cleared
polynomial reduces to a scalar times a monomial. Thus the quadratic
character of $z$ agrees there with the principal one. Subtracting
the two smoothed prime sums with an interior bump gives
$n\ll\sqrt n \log(4z)+\sqrt n\log^2 n$ under the stated hypotheses,
where the second term allows prime powers. This is the only use of
the first-band estimate.

Set $Y=\kappa m/t^{k_0}$. We show that $p F(p)\le Yn$ costs
$O_{b,c}(Y t^{k_0})$ in logarithmic weight, with the implied constant
independent of fixed $0<\kappa<1$ for all sufficiently large $t$
depending also on $\kappa$. There are $O_{b,c}(t^{k_0})$ possible
orders $f$ because $f\mid\varphi(n)$ and only the exponents at the
primes of $b$ in $\varphi(n)$ can grow. For fixed $f$, put
$$
 M_f=\prod_{\ell^a\parallel n}\ell^{\max(1,a-v_\ell(f))}.
$$
All solutions of $x^f=1\bmod n$ lie in at most
$\prod_{\ell\mid bc}(\ell-1)$ reduced classes modulo $M_f$.
Indeed two solutions equal modulo $\ell$ have ratio $y=1\bmod\ell$
satisfying $y^f=1\bmod\ell^a$. Lifting the exponent at the odd prime
$\ell$ gives $y=1\bmod\ell^{\max(1,a-v_\ell(f))}$.
Moreover $n/M_f\mid f$ and $f/(n/M_f)$ divides
$\prod_{\ell\mid bc}(\ell-1)$, by $f\mid\varphi(n)$.
So $X=Yn/f$ satisfies $X/M_f\asymp_{b,c}Y$.
The [Brun–Titchmarsh inequality](https://www.math.dartmouth.edu/~carlp/aks240817.pdf#page=36)
up to $X$ gives $O_{b,c}(Y/\log m)$ primes per class, since
$M_f/\varphi(M_f)=O_{b,c}(1)$ and $\log Y\sim\log m$.
Each logarithm is at most $3\log m$. Sum over $f$ and choose $\kappa$
small enough to lose at most $c_0m/2$. Primes dividing $n$ cost $O_{b,c}(1)$.

For $p\nmid n$, $p\le n$ and $p\mid R_d(n)$, reduction at the largest
power $p^a\le n$ shows that a primitive root of order $d$ is a zero of
$\sum_{i=1}^{\lfloor n/p^a\rfloor}X^i/i$ in characteristic $p$.
Its degree is $\operatorname{ord}_d(p)< n/p$ after removing $X$.
Since the reduction of unit groups has kernel of size at most $n/d$,
$pF(p)<n^2/d$. This proves the final assertion of (9).

Two consequences concern the same products tested in §6.

* For every $t$ outside (8), after discarding $O_{b,c}(\log H)$ initial
  positive indices, all $J$ individual upper factors remain independent
  when recording **only** the valuation parities at $p>n$ with
  $pF(p)>\kappa m^3/t^{k_0}$. Indeed $q^J\le H^\gamma$ and all their
  conductors exceed $mt^{k_0}/\kappa$. Every nonempty product has the
  weight in (9) on these coordinates. For the full product (9) still
  applies, but one cannot deduce $p>n$ in general from this argument.
* For $b=q$ an odd prime and $c=1$, take $u\ge H+2\log_q H$.
  Outside $O_{q,\epsilon}(H^{3/4+\epsilon})$ indices, the product
  $$\prod_{2u<i\le2t} R_{q^i}(q^{2t})$$
  has odd valuations of weight $\gg q^t$ at $p>q^{2t}$ satisfying
  $pF(p)>\kappa q^{3t}/t$. Indeed take $D=1$ and twist by the entire
  earlier block through $2u$ in §6. The segment is nonsquare, and
  $q^{2u+1-t}/t\ge q^{u+1-H}/(u+H)$ tends to infinity uniformly
  (the right side increases with $u$). Apply (9) with $k_0=1$.
  The number of new factors can be as large as $2H$. Their mutual
  cancellations have already been taken into account.

## 8. Verification and limits

~~~sh
lake exe cache get
lake build Yamamura.Research.GeometricCosetMoments
python3 Yamamura/Research/check_geometric_cosets.py
python3 -m unittest discover -s tests
python3 scripts/generate_status.py --check
python3 scripts/verify.py --report .lake/geo.json
~~~

The finite Lean results in §3 use the pinned Lean and Mathlib 4.36.0.
The frequency decomposition, the character and prime estimates, the
application to the moving conductors and the large-prime conclusions
are outside those declarations. No analytic hypothesis is added to Lean.

The Python 3.12.16 check uses every prime $5\le p\le500$ for which
the largest prime $r\mid p-1$ satisfies $r>k=(p-1)/r$, $r\nmid15$,
$2^k\ne1\bmod p$. With $b=3,c=5,D=9$ it checks all seven nonempty
divisor selections, all divisors of the indicated period and all starting
classes modulo $v$, starting at $t=16$. Periodicity is tested over two
cycles. For a finite supply of pairs we use all primes up to
$\lfloor p^{1/3}\rfloor+5$ below $r$ and coprime to $9(p-1)$,
select a largest coset of multipliers and skip the correlation test if the
pool is empty. These are finite controls, separate from the large-$P$
selection in §3. The computation uses exact rational projections.
It found 46 primes, 26 nonminimal periods, 1,771 projection checks
including 89 strict increases under refinement, and 525 pair checks.
The finite coset estimate gave a mean-square bound below 1 in 357 cases.

The first unresolved objective is to exclude **each** exceptional $t$,
already for $b=3,c=1$, or to reduce them to an effective finite list
and check it. The estimate gives no last exceptional exponent. It does
not settle #871 or address all prime roots in #870.
