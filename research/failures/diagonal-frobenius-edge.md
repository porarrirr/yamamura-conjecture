# The moving-band diagonal Frobenius selector is not universal

Proposed auxiliary claim for [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1):
for each strict-Q3 odd square \(n\), there exist a band \(2\le b<p\)
and prime power \(q=p^e\), \(e\ge1\), with \(n=(b+1)q-b\).
This would supply a candidate input to the period-free sign method
(and would still require negative character). It is false already
at \(n=317^2=100489\), in Q3 for \(k=16\).

Indeed \(m=b+1\) must divide \(n-1=2^3\cdot3\cdot53\cdot79\);
\(m\le p\le q\) implies \(m(m-1)\le n-1\), hence \(m\le317\).
For each divisor \(3\le m\le317\) a pair of distinct prime factors of
\(q=(n-1)/m+1\) is:

| \(m\) | \(q\) | Two distinct prime factors |
|---:|---:|---:|
| 3 | 33497 | 19, 41 |
| 4 | 25123 | 7, 37 |
| 6 | 16749 | 3, 1861 |
| 8 | 12562 | 2, 11 |
| 12 | 8375 | 5, 67 |
| 24 | 4188 | 2, 3 |
| 53 | 1897 | 7, 271 |
| 79 | 1273 | 19, 67 |
| 106 | 949 | 13, 73 |
| 158 | 637 | 7, 13 |
| 159 | 633 | 3, 211 |
| 212 | 475 | 5, 19 |
| 237 | 425 | 5, 17 |
| 316 | 319 | 11, 29 |

Lean checks this exact exclusion in
`Yamamura.Research.HigherBandFrobenius.no_diagonal_317`;
replay the independent integer enumeration with
`python3 Yamamura/Research/check_higher_band_frobenius.py`.
This excludes **every depth**, not just primes or a small bank of
bands. It does not refute the conjecture: using \(n-1+4\) instead,
\(m=259,\ p=389,\ e=1\) gives a negative unit, independently replayed
from \(K_{258}\); see [the strategy](../strategies/higher-band-frobenius.md).
