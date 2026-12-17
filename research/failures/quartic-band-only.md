# A fourth root alone does not put a prime in the second band

The [candidate supply](../strategies/quartic-band-two.md) for
[#870](https://github.com/porarrirr/yamamura-conjecture/issues/870)
cannot guarantee a witness for every odd prime $q$
with $q^2$ in the third dyadic quarter. The stronger claim would require
some candidate for $q$ satisfying $2p^e\le q^2<3p^e$.

Take $q=29$. Its square 841 is strictly between 768 and 896.
Every candidate has $p\equiv1\bmod116$, so $p>4q$ and necessarily
$e=1$. In $(841/3,841/2]$ the progression has only 349. But
$4^{29}\equiv227\bmod349$, so this fails the required congruence.

Reproduce with `python3 Yamamura/Research/check_quartic_band_two.py`
under CPython 3.12.16. This counterexample concerns the stated
strengthening only. It is below the residual cutoff and says nothing
against the conjecture or against other possible second-band primes.
