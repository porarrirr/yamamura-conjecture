# The radical of the inverse period does not suffice

For [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870) and
[#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
This concerns the hypothesis of [`inverse-period-detects`](../strategies/inverse-split-period.md).

**Rejected claim.** Let $m$ be odd, $p>3$ a prime equal to $3\bmod8$,
$2p^e\le m^2<3p^e$ for some $e\ge1$. Suppose all primes dividing
$v=(p-1)/2$ divide $m^2+1$. Then $3(2^{m^2}+1)$ is nonsquare modulo $p$.

Take $p=3251$, $e=4$, $m=14947067$. Here $v=5^3\cdot13$ and

$$
 223407564276002=2p^4 < m^2=223414811902489
                  <3p^4=335111346414003 .
$$

This also lies in the strict third quarter for $2^{47}$.
The remainder of $m^2+1$ modulo $v$ is $1365=21\cdot65$, so both
prime divisors occur but even $25$ does not divide $m^2+1$.
One has $2^{m^2}\equiv1007$ and $3(1007+1)=3024\equiv905^2\bmod p$.
The erroneous criterion would count this prime as a detector.

Replacing $m$ by $mp^j$ and $e$ by $4+2j$ preserves the band and
both modular tests, since $p\equiv1\bmod p-1$. Even the third-quarter
restriction recurs infinitely often by irrational rotation with step
$2\log_2 p$, irrational by unique factorization.

This refutes the single-prime implication. It says nothing about other
witnesses for the same root. The actual proof retains maximal prime
powers in the finite bound and estimates the weight of repeated
factors separately in the sieve.

The single pair and a positive control at $m=14947057$ are checked by
`python3 Yamamura/Research/check_inverse_split.py` with Python 3.12.16.
