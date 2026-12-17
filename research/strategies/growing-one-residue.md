# The first missing prime power in the second band

[Prime roots #870](https://github.com/porarrirr/yamamura-conjecture/issues/870) ·
[Composite roots #871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
The finite argument uses [GrowingResidues.lean](../../Yamamura/Research/GrowingResidues.lean).
No analytic axiom occurs in the code.

## Finite statement

Put $L_Y=\operatorname{lcm}(1,\dots,Y)$. Fix positive $U$ and a closed
degree interval $[A,H]$. For $b=r^{a+1}\le Y$ with $r$ prime and
$b\nmid8$, test each $1\le j<r$. A test succeeds if there are a prime
$p\ge5$, $e\ge1$, $d\mid U$ and $x\in\mathbb F_p$ with
$$
  2p^e\le A\le H<3p^e,\qquad x^b=1,\quad x^d=2^d,\qquad
  \left(\frac{3(1+2x^{r^a j})}p\right)=-1.                  \tag{1}
$$
This is the finite input `Supply`. All four choices can change with the digit.
If $d$ is invertible modulo $b$ and $(2^d)^b=1$, use $x=(2^d)^{d^{-1}\bmod b}$.
There is no restriction $d\equiv1\bmod b$.

For any odd $m$ with $n=m^2\in[A,H]$ and $U\mid n-1$ the value is exact,
$$
  2^n=2x^{(n-1)\bmod b}\pmod p.
$$
If $L_Y\nmid n-1$, some prime power at most $Y$ fails to divide $n-1$.
Take the first missing power of its prime. The corresponding nonzero
digit gives (1), so $p$ detects $m$. The discriminant is nonsquare and
the group symmetric at every degree $(mp^i)^2$, $i\ge0$, by the
[checked band implication](../../Yamamura/Research/OddSquareCriterion.lean).
In particular a residual root in this class must have $L_Y\mid n-1$.
Conversely when $L_Y\mid n-1$ every row with $b\le Y$ and $d\mid U$
gives 9. Other primes can still detect the root.

The interval and $U$ can be fixed before choosing the root. The
[fixed modulus construction of #949](https://github.com/porarrirr/yamamura-conjecture/blob/0544cd34946881ca5541a6b4e6533b398b9661ed/research/strategies/one-residue-kummer.md)
realizes whole sign tables at one prime. Here a first digit only requires
one sign at a time. This also avoids keeping the base prime fixed as in
[#946](https://github.com/porarrirr/yamamura-conjecture/pull/946).

## Two unconditional finite checks

Run from the repository root with CPython 3.12.16, standard library only.

```sh
python3 Yamamura/Research/check_growing_residues.py
lake build Yamamura.Research.GrowingResidues
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/growing.json
```

1. $A=3\cdot2^{254}$, $H=\lfloor1.01A\rfloor$, $U=1417694555596$,
   $Y=9$. Six primes $103,1543,2141,4391,4397,6733$ cover all 14
   digits. Even restricting to $m\equiv1\bmod U$ gives
   $1\,010\,423\,745\,942\,366\,523\,664\,660$ roots with $2520\nmid m^2-1$.
   The script counts progressions modulo $\operatorname{lcm}(U,2520)$
   between exact square root endpoints. The Lean instance is
   `nine_tower`. The count is separate.
2. $Y=64$, $U=2\prod_{64<q\le3000}q$ over primes, $A=3\cdot2^{8503}$,
   $H=\lfloor1.01A\rfloor$. Check every $p=1+2bv$ with $v\le6000000$
   a product of two distinct primes from that product, $b$ odd from
   3 to 63 or $16,32,64$, in the common second band. Use $d=2v$
   for odd $b$ and $d=v$ otherwise. Exact integer roots give all band
   endpoints and trial division verifies primality. There are 80,199
   candidate pairs and 6,858 prime rows. None of the latter has a zero
   entry. Every one of the 499 digits has at least 34 witnesses.
   For each of the 34 moduli $B$, extend each row for $b\mid B$ by
   periodicity to labels $1,\ldots,B-1$. All 34 matrices have binary
   rank $B-1$, with 1,101 pivots in total. These are ranks of
   **label tables**, which include labels not attained by a square.
   For each odd $B$ the script constructs one root for each attained
   nonzero label by CRT with $m\equiv1\bmod U$, and checks one
   negative row by direct modular powering with exponent $m^2$.
   This gives 411 checks, counting a label separately at each modulus.
   The large tables and these counts are outside Lean.

These are detected roots outside the residual set. The missing general
input is a supply of tests at a prescribed root, or another argument
when its available common divisors do not support such tests.
