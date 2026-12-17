# An entire dyadic interval by successively forcing divisors of the degree minus one

For [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870)
and [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
This is a finite arithmetic proof candidate. It uses no GRH, no
assumption on prime distribution and no prescribed congruence on
the root beyond oddness. The large certificate is checked in Python.
The [Lean module](../../Yamamura/Research/ForcedBandInterval.lean)
separates the general induction and the first three steps from the
remaining computation.

## Statement

For every positive odd $m$ in
$$
                   2^{6525}\le m^2<2^{6526}
$$
the discriminant of the truncated logarithm is nonsquare and its
Galois group is the symmetric group. Put
$$
             A=6\cdot2^{6523},\qquad H=7\cdot2^{6523}.
$$
In the difficult quarter $A\le m^2<H$, one of **6,143** listed
primes $p\le586037813$ detects $m$. The prime may depend on $m$.
The same prime gives nonsquare discriminant and symmetric group at
all degrees $(mp^i)^2$, $i\ge0$. There are more than $6\cdot10^{980}$
odd roots in the difficult quarter alone. The rest of this dyadic
interval follows from the already checked
[other three quarters](../../Yamamura/Research/OddSquareCriterion.lean).
This is a separate window, with no claim about a contiguous increase
in the verified prefix.

## Induction

Set $n=m^2$ and suppose no second-band prime detects the given root.
Initially $8\mid n-1$. If we have deduced $U\mid n-1$, choose any
integer $r\ge2$. The next digit $j=(n-1)/U\bmod r$ must satisfy
$$
               1+Uj\equiv a^2\bmod r\qquad(0\le a<r).
$$
This includes $a=0$. One cannot restrict $m$ to units.
For every possible **nonzero** digit supply one prime $p\ge5$ and
a positive exponent $e$ such that
$$
   2p^e\le A,\quad H\le3p^e,\quad
   z=2^U\bmod p,\quad z^r=1,\quad
   \left(\frac{3(1+2z^j)}p\right)=-1.                            \tag{1}
$$
Indeed $2^n=2z^j\bmod p$, which would detect this root. Thus
$j=0$, giving $Ur\mid n-1$. Neither primality of $r$ nor
$(U,r)=1$ is needed. One can revisit the same prime repeatedly.
The rows and the exponents may change at every step. Whenever
$U\ge H$ the divisibility contradicts $0<n-1<H$.

This changes the order of the quantifiers in
[#914](https://github.com/porarrirr/yamamura-conjecture/pull/914)
and [#1030](https://github.com/porarrirr/yamamura-conjecture/pull/1030).
We apply each row to the roots left by earlier rows. Starting from 8,
we deduce an increasingly large divisor of $n-1$ under
the assumption of failure. A large final divisor alone would be
useless without checking all the intervening steps.

| step | input $U$ | $r$ | nonzero digits | primes | output |
|---:|---:|---:|---|---|---:|
| 1 | 8 | 2 | 1 | 257 | 16 |
| 2 | 16 | 3 | 2 | 7 | 48 |
| 3 | 48 | 3 | 1, 2 | 109 | 144 |
| 4 | 144 | 7 | 2, 5, 6 | 29, 5419 | 1008 |

The first three exponents are 815, 2324 and 964. No actual exponent
$m^2$ has to be expanded. In the [Lean source](../../Yamamura/Research/ForcedBandInterval.lean)
the propositions are named `Covers` and `Forced`. A chain to the upper
endpoint implies the detection, tower and whole dyadic conclusions
by `Forced.detect`, `Forced.tower` and `Forced.dyadic`.
The numerical input after 144 is **outside** Lean.

## Reproduction

On CPython 3.12.16, standard library only, run the following commands from the repository root.

```sh
mkdir -p .lake
python3 Yamamura/Research/check_forced_band_interval.py --write .lake/steps.txt
python3 Yamamura/Research/check_forced_band_interval.py --read .lake/steps.txt
lake build Yamamura.Research.ForcedBandInterval
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/forced.json
```

Each certificate line consists of $r$ and the primes for that step.
Its generated text has SHA-256
`716a69d1a967165fdb5fe5460390c70ff005d5bdebf7090b9c42312ca682df00`.
The first eleven small lists are embedded in the
[script](../../Yamamura/Research/check_forced_band_interval.py).
They were found by scanning small primes, grouping by the order
of 2 and testing which digits could still occur. Their product
of multipliers brings $U$ from 8 to 26,771,144,400. Subsequently
try the primes $r\le7000$ not yet dividing $U$, in order. Skip
the ones that fail. Try $p=1+rd$ with $d$ in a growing list of
even divisors of $U$ below one million. Retain a prime only if
it covers a previously uncovered digit. Stop expanding this list
after reaching 60,000 entries. The generator uses logarithms to
locate likely bands, Fermat screening, trial division, modular
inversion for the admissible labels and Euler's criterion for signs.

The independent checker takes only the list and the two endpoints.
It uses trial division by all odd integers through the integer
square root, binary search for the exponent using integer powers,
direct reduction of $2^U$, all square residues modulo $r$ and
the Jacobi algorithm via quadratic reciprocity. It does not assume
$p=1+rd$, trust a bound on the search primes or require $r$ to be
prime. In particular an Euler or Jacobi value of zero never
eliminates a digit. There are 625 steps, 665,403 admissible nonzero
digits and 6,143 distinct primes. The last multiplier is 4,621.
The final $U$ has 6,538 bits and $\lfloor U/H\rfloor=2867$.

## What is missing

There is no guarantee of the first step, much less continued growth,
at an arbitrary dyadic index. In particular the band condition
depends on that index even when $U,r,p$ are fixed. The next
pointwise problem is to force a divisor larger than the interval
endpoint for every remaining index, or to handle the surviving roots
at a stalled step by a different witness. The 625-step certificate
does not provide either uniform statement.
