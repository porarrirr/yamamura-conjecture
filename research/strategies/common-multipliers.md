# One residue class of multipliers with no primality condition

This is a formalization for [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870)
and [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
The [Lean file](../../Yamamura/Research/CommonMultipliers.lean)
depends only on the existing odd-square criterion and Mathlib.

Put
$$
 B=5\cdot2^{2046},\qquad C=\lfloor101B/100\rfloor,\qquad
 M=946616393923200.
$$
For **every** integer $a\in[B,C]$ with $a\equiv1009\pmod M$,
every positive odd $u\le1001$ and each $1\le j\le3$, the degree
$n=(u a^j)^2$ has nonsquare discriminant and Galois group $S_n$.
There is no condition on the factorization of $a$ or its gcd with $u$.
There are 1,503 parameter pairs $(u,j)$ for each multiplier. The
statement counts pairs, with no claim of disjointness between families.

* `detects` gives a prime $p$ for the root $u a^j$.
* `symmetric` gives such a prime with both conclusions for every
  degree $(u a^j p^t)^2$, $t\ge0$.
* `block` removes the interval and congruence hypotheses by taking
  $a=M(\lfloor B/M\rfloor+1+k)+1009$ for $0\le k<2^{1991}$.
  This progression is strictly increasing since $M>0$.

For $u=j=1$ the whole interval lies in the strict third quarter since
$B^2=(25/16)2^{4096}$ and $C^2\le(101/100)^2 B^2<(7/4)2^{4096}$.
In particular the dyadic test alone misses these examples.
Each initial root has a second-band witness, so the theorem does
not presume or exhibit an element of the residual set. The next
missing step is a witness for an arbitrary prescribed root outside
the covered families.

## Why a single congruence works

For each $(u,j)$ the generator finds a prime $5\le p\le5000$ and
an exponent $e>0$ with
$$
 p-1\mid M,\qquad 2p^e\le(uB^j)^2,\qquad (uC^j)^2<3p^e .
$$
It also requires $3(2^{(u\cdot1009^j)^2}+1)$ to have Euler test
value $-1$ modulo $p$. Monotonicity places the actual degree in the
same band. Congruence modulo $p-1$ gives the same value by Fermat.
The Euler test rules out zero as well as nonzero squares.
The existing `Detects.tower` supplies the discriminant and group results.

[PR #975](https://github.com/porarrirr/yamamura-conjecture/pull/975)
uses a 915-bit modulus for the stronger goal of independence of
every conductor at prime multipliers. Here only a witness for the
full product is needed. Restricting to these tests and removing
unnecessary prime powers from the modulus gave the displayed 50-bit
$M$, which divides $\operatorname{lcm}(1,\ldots,640)$. The Lean
theorem does not use the progression construction, prime certificate,
analytic estimates or rank claims of that PR.

## Verification

Each table has 501 words, one for each successive odd $u$, least
significant word first in base $10^8$. A word is $10000p+e$.
The three tables use 136 distinct primes between 7 and 4969, with
$335\le e\le4384$. The kernel checks each word, including primality
by coprimality with a factorial covering all potential small divisors.
The cutoff is 4, 10 or 71 according to the bound on $p$.
All modular and interval tests use natural-number arithmetic.
No correctness of the Python search is required for the Lean theorem.

Reproduce with CPython 3.12.16 (standard library), Lean 4.36.0
and the pinned Mathlib.

```sh
python3 Yamamura/Research/generate_common_multipliers.py > .lake/tables.txt
grep '^private def data' Yamamura/Research/CommonMultipliers.lean | diff - .lake/tables.txt
lake build Yamamura.Research.CommonMultipliers
lake env leanchecker --verbose Yamamura.Research.CommonMultipliers
python3 scripts/verify.py --report .lake/multi.json
```
