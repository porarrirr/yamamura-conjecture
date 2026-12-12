# A zero first fibre moment does not imply a real cover

Rejected strengthening of the positive fibre Gram test in [the strategy note](../strategies/positive-fibre-gram-cut.md), associated with [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1).

At the actual degree 25 and prime 149 the first moment of $F_{25}(x)F_{25}(x^{-1})$ vanishes on the upper fibre over the lower quadratic factor $X^2+41X+1$. The sector is relatively split, yet the full stationary gcd is 1. The second power sum is 7 and the second elementary coefficient is 71 modulo 149. Thus all five real fibre lifts remain unhit despite the vanishing sum. The example does not assert a lower contact.

This refutes the proposed converse, including at above-degree relatively split primes. It does not invalidate the necessary Gram cut obtained by taking a lower norm gcd. Replay Yamamura/Research/check_positive_fibre_gram_cut.py with python-flint.
