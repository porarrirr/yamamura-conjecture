# Simultaneous limits on small-prime and bounded-band selectors

For [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870)
and [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
Graph node `bounded-band-selectors`. The uniform obstruction has
a [paper argument](../strategies/uniform-band-limits.md).
The actual product and divisor implication is
[checked separately](../../Yamamura/Research/UniformBandLimits.lean).

Fix $X=2^{k/2}$, $t=\log X$, $L=\log t$ and a fixed integer $J\ge3$.
For $m^2$ in the strict third quarter of this block let
$b_p=\lfloor m^2/p^{\lfloor\log_p m^2\rfloor}\rfloor$.

**Restricted claim.** Every sufficiently large odd prime root, or every
sufficiently large root of a specified prime factorization pattern,
has at least one nonsquare conductor resultant over some $\mathbb Q_p$
in the following union, for arbitrarily small fixed $c>0$.

* $p\le c\sqrt{tL}$, with all digits allowed.
* $b_p\le J$ and $p\le c^2tL/J$.
* $b_p\in\{2,3\}$ and $p\le c\,tL^2/\log L$.
* $b_p=1$ and $p\le m^2$.

For sufficiently small $c$ the construction in §§1–5 of the linked
note gives a family in **every** sufficiently large block on which all
the indicated factors are local squares at once. The geometric sums
at the roots of the reduced polynomial are all 1. This makes every
nontrivial divisor product 1 modulo the selected odd primes in the
first three ranges, even when the leading degree drops. In the last
range the monomial already has square norm. At 2 use the actual
modulo-eight calculation.

**Finite test.** The command
`python3 Yamamura/Research/check_uniform_limits.py` certifies a prime
root and a semiprime root at dyadic indices 1920 and 3840, with
cutoffs 37, 73 for digits at most 5, and 600 for digits 2 and 3.
Both have larger second-band detectors. These finite checks do not
estimate $c$ or the first index at which the asymptotic argument works.

The obstruction leaves higher bands outside these ranges, larger
primes, and global tests available. It gives no counterexample to
Yamamura's conjecture and no proof of a nonempty residual set.
