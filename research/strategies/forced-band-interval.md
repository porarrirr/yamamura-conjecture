# Six entire dyadic windows by forcing divisors of the degree minus one

For [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870)
and [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
The argument is finite. It uses no GRH, no
assumption on prime distribution and no prescribed congruence on
the root beyond oddness. All six certificates are checked in Python.
The [Lean module](../../Yamamura/Research/ForcedBandInterval.lean)
proves the general induction and the first three steps for $k=6525$.
[Window328](../../Yamamura/Research/ForcedWindow328.lean) supplies
the whole computation for $k=328$ in Lean. The other five numerical
certificates are proof candidates outside Lean.

## Statement

For each $k$ in the table and every odd $m$ with $2^k\le m^2<2^{k+1}$,
the discriminant of the truncated logarithm is nonsquare and its
Galois group is the symmetric group. Put
$$
             A=6\cdot2^{k-2},\qquad H=7\cdot2^{k-2}.
$$

| $k$ | steps | admissible nonzero digits | distinct primes | largest prime | final $U$ bits | $\lfloor U/H\rfloor$ |
|---:|---:|---:|---:|---:|---:|---:|
| 328 | 51 | 3,375 | 285 | 38,447,813 | 334 | 20 |
| 402 | 66 | 4,121 | 361 | 12,852,001 | 411 | 284 |
| 863 | 120 | 16,136 | 801 | 236,293,201 | 873 | 406 |
| 2196 | 251 | 88,568 | 2,005 | 496,215,721 | 2,202 | 27 |
| 2449 | 269 | 110,852 | 2,286 | 190,943,773 | 2,451 | 2 |
| 6525 | 625 | 665,403 | 6,143 | 586,037,813 | 6,538 | 2,867 |

Consider $k=6525$. In the difficult quarter $A\le m^2<H$, one of **6,143** listed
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

Here is the start for $k=6525$.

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
The numerical input after 144 for $k=6525$ is **outside** Lean.

## Checking the full 328 window in the kernel

For $k=328$, each of the 51 multipliers is prime. In `Window328`,
each block has one 34-bit word for each digit from $r-1$ down to 1,
least significant word first. Zero requires a proof that $1+Uj$
is a nonsquare modulo $r$. A positive word encodes $256p+e$.
The checker verifies the band, the period and the quadratic character
by integer modular powers. To check primality, it verifies
$5\le p\le b^2$ and $\gcd(p,b!)=1$. Here $b$ is 9, 79 or 6201
according as $p\le81$, $81<p\le6241$ or $p>6241$. A composite
would have a divisor in $[2,b]$. The smaller cutoffs avoid including
the candidate prime itself in the factorial. For negative character it checks nonvanishing
as well as failure of Euler's square test. The proof of correctness
uses Fermat's theorem only after establishing primality.

Each block has its own proof by `decide +kernel`. The table may be
regenerated in Python. No fact about the generator, its runtime, or
the Python checker is a premise of `Window328.chain` or `Window328.result`.
The chain forces a 334-bit modulus. The general dyadic theorem
then discharges the full interval, including roots divisible by
a witness prime.

## Reproduction

On CPython 3.12.16, standard library only, run the following commands from the repository root.

```sh
mkdir -p .lake
python3 Yamamura/Research/check_forced_band_interval.py --write .lake/steps.txt
python3 Yamamura/Research/check_forced_band_interval.py --read .lake/steps.txt
for k in 328 402 863 2196 2449; do
    python3 Yamamura/Research/check_forced_band_interval.py --k "$k" --write ".lake/steps$k.txt"
done
python3 Yamamura/Research/check_forced_band_interval.py --k 328 --lean-rows .lake/rows328.lean
sed -n '/^-- BEGIN GENERATED TABLE$/,/^-- END GENERATED TABLE$/p' \
    Yamamura/Research/ForcedWindow328.lean | sed '1d;$d' | cmp - .lake/rows328.lean
lake build Yamamura.Research.ForcedWindow328
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/forced.json
```

Each certificate line consists of $r$ and the primes for that step.
For $k=6525$ (the default) the generated text has SHA-256
`716a69d1a967165fdb5fe5460390c70ff005d5bdebf7090b9c42312ca682df00`.
For this index the first eleven small lists are embedded in the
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

[A growing obstruction](../failures/bounded-first-multiplier.md) shows
that no bounded first multiplier works for all indices, even with
subdivision of the quarter. Any uniform argument using this induction
must address the initial step as well as subsequent growth. In particular the band condition
depends on that index even when $U,r,p$ are fixed. The next
pointwise problem is to force a divisor larger than the interval
endpoint for every remaining index, or to handle the surviving roots
at a stalled step by a different witness. The 625-step certificate
does not provide either uniform statement.
