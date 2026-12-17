# The first multiplier cannot stay bounded

This concerns the [divisibility induction](../strategies/forced-band-interval.md)
for [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870)
and [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
It applies to the exact definition of
`Covers` in [ForcedBandInterval](../../Yamamura/Research/ForcedBandInterval.lean).
It is a paper proof extending the simultaneous recurrence idea in
[#573](https://github.com/porarrirr/yamamura-conjecture/pull/573)
to a growing cutoff on the **order** of the primes used.

## False claim

Some absolute $R$ suffices to take the first nontrivial step from
$U=8$ with $2\le r\le R$ in every sufficiently large third quarter,
even if one may first subdivide the quarter and use separate steps.

## Obstruction

For every integer $R\ge 2$ there is a dyadic index
$$
    R\le k < R\, 2^{8R(R+1)}
$$
at which no such step is possible on **any nonempty subinterval**
of $[6\cdot 2^{k-2},7\cdot 2^{k-2})$. In fact no degree there
belongs to the second band of any prime $p\ge5$ with
$\operatorname{ord}_p(256)\le R$.

Indeed the digit $j=1$ is always admissible at the first step,
since $1+8=3^2$ (reduce 3 modulo $r$). Its witness must have
$256^r=1\bmod p$. Hence it lies in the finite set $P$ of primes
$p\ge5$ dividing
$$
   D=\prod_{s=1}^{R}(256^s-1)<2^{4R(R+1)}.
$$
This restriction holds even if $r$ is composite and there is no
independent upper bound on the primes in a row.

For $p\in P$ take $b_p=\lceil8\log p\rceil$, using natural logs.
Partition the unit cube into $B=\prod_{p\in P}b_p$ boxes with side
lengths $1/b_p$. Two of the $B+1$ points
$$
    \big(\{tR\log 2/\log p\}\big)_{p\in P},\qquad 0\le t\le B
$$
lie in the same box. For the positive difference of their indices
times $R$, say $k$, we have $R\le k\le RB$ and integers $a_p$ with
$|k\log 2-a_p\log p|<1/8<\log(8/7)$. Since
$b_p\le p^2$ for $p\ge5$, we have $B\le D^2$. Put $X=2^k$.
For each prime in the set,
$$
    \frac78 X < p^{a_p} < \frac87 X .
$$
If $e\ge a_p$ then $2p^e>7X/4$. If $e<a_p$ then
$3p^e<24X/(7p)<3X/2$. Both cases exclude $2p^e\le n<3p^e$
at every $n$ in the stated quarter. This already rules out
the first row, independently of its quadratic character.

## Size of the obstruction

The same argument gives a stronger asymptotic estimate. For $R\ge3$,
$b_p\le9\log p$. The primes at most $R$ contribute at most
$R\log(9\log R)$ to $\log B$. For the others, the function
$\log(9x)/x$ decreases on $x\ge1$, so
$$
 \log B \le R\log(9\log R)
    +4R(R+1)\log 2\ \frac{\log(9\log R)}{\log R}.
$$
Thus $\log k=O(R^2\log\log R/\log R)$. Along unbounded indices $k$,
any successful first step needs
$$
       r\gg\sqrt{\frac{\log k\,\log\log k}{\log\log\log k}} .
$$
For the inversion, put $y=\log k$. If $R\ge y$ the assertion is
immediate. Otherwise $\log R\gg\log y$ by the preceding bound and
$\log\log R\le\log\log y$, which gives the displayed inequality.

The proof is independent of any search or assumption on logarithmic
independence. It leaves open an unbounded first multiplier, a different
initial divisibility condition, and detectors outside this band. It
gives no example of a square discriminant over the rationals.
