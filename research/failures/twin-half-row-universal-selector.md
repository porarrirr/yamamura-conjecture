# Both prime half-rows can give square local discriminants

For [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1).
The strengthened selector that tries both the norm-one prime
$p=2N-1$ and the fully split prime $p=2N+1$ (when both are
prime) does not witness every strict-Q3 odd square.

At $N=951^2=904401$, the primes 1808801 and 1808803 give
valuation zero at every critical factor. The full units up to
a square are 374383 and 195030, respectively, with roots
486654 and 442758 in the corresponding prime fields.
The second full product was independently reproduced by
the split Cayley single-quotient product. At 13 the actual
degree has nonsquare normalized unit 6, so Yamamura
nonsquareness for this degree is not in doubt.

    python3 Yamamura/Research/check_split_half_row_cayley.py

See [the full computations](../strategies/split-half-row-cayley.md).
The failure is not limited to a density argument, a synthetic
constant shift, or an undetected singular lift.
