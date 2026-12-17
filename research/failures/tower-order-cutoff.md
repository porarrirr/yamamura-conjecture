# A growing order cutoff cannot give pointwise tower detection

Obstruction for [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871),
[the effective tower bound](../strategies/effective-towers.md) and its
[inverse-residue refinement](../strategies/inverse-towers.md).
Compare [#158](https://github.com/porarrirr/yamamura-conjecture/tree/bf5fb062d60fa7d6855b2bf473a34dc0843ece78)
on avoiding fixed finite sets of primes.

**Rejected auxiliary claim.** At $c=1$, for all sufficiently large
$H$ the second-band tests used in either tower bound detect every
strict third-quarter root $m=b^t$ with $H<t\le 2H$. Here $b>1$
is fixed and odd. The obstruction concerns the size of
$\operatorname{ord}_p(-2)$, without a separate bound on $p$ or on
the exponent of the prime power.

**A stronger failure.** For every $0<\epsilon<1$ there is an effective
$\kappa=\kappa(b,\epsilon)>0$ such that every sufficiently long interval
of $H$ consecutive positive integers contains $\gg H^{1-\epsilon}$
exponents $t$ with the following properties.

* $m=b^t$ has $3/2<m^2/2^{\lfloor\log_2 m^2\rfloor}<7/4$.
* For **every** prime $p\ge5$ with $d=\operatorname{ord}_p(-2)$
  coprime to $b$ and $d\le\kappa\log H$, the value
  $3(1+2^{m^2})$ is 9 modulo $p$. Hence $p$ cannot give
  [a second-band detection](../../Yamamura/Research/OddSquareCriterion.lean).

Put $K=\lfloor\kappa\log H\rfloor$ and $T=\operatorname{lcm}(1,\ldots,K)$.
We have $\log T\le4K$: at a power of two $2s$, the increment over
$s$ in the log lcm is at most $\log\binom{2s}{s}\le 2s\log2$,
since each prime power in $(s,2s]$ contributes one carry in the
factorial valuation formula. Sum over powers of two up to the first
one at least $K$. For $T\mid t$ we have $n=m^2=(b^2)^t\equiv1\pmod d$
by Euler's theorem, as $\varphi(d)\le K$. Consequently
$(-2)^n\equiv-2\pmod p$, proving the second assertion.

For the first, put $\theta=\log(b^2)/\log2$. By
[Matveev's theorem in Bugeaud–Mignotte–Siksek, Theorem 9.4](https://arxiv.org/pdf/math/0403046#page=16)
there exists an effective $C_b\ge1$ such that
$\|k\theta\|\ge (2k)^{-C_b}$ for $k\ge1$.
Indeed $(b^2)^k 2^{-l}\ne1$ for any $l$, and with $l$ the nearest
integer to $k\theta$ the theorem uses two fixed heights and
$\log\max(k,|l|)\ll_b\log(2k)$. Take
$\kappa=\min(\epsilon/8,1/(16(C_b+1)))$.
The admissible indices $t=Tj$ give $H/T+O(1)$ consecutive $j$.
At every fixed positive frequency $h$ the mean exponential sum for
$Tj\theta$ has magnitude
$$
 \ll\frac{T}{H\|hT\theta\|}\ll_{b,h} H^{-3/4}
$$
uniformly in the starting point. Hence a positive fraction have
fractional part in $(\log_2(3/2),\log_2(7/4))$. For an effective
threshold one can approximate the interval as in §5 of the main note
using fixed endpoint widths and fixed Fejér order. This proves the
claim since $T\le H^{4\kappa}$.

The orders in the two tower bounds are coprime to $b$ and at most
$o(\log H)$, so the obstruction applies. This neither asserts
`Residual` nor a square discriminant on these progressions. A direct
pointwise proof here would need further tests, for example orders
sharing a factor with $b$, larger orders, or evidence from another band.
