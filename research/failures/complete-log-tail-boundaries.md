# What the complete-log tail test does not imply

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1),
[#678](https://github.com/porarrirr/yamamura-conjecture/pull/678)
and [terminal-band tail analysis](../strategies/complete-log-tail-depth.md).

**Inversion of the leading polynomial does not pair depths.**
At strict-Q3 \(N=5479580015^2\), \(p=59\), \(a=10\), \(e=15,f=0\),
the two residue roots \(45\) and \(21=45^{-1}\bmod59\) are both
leading singular. At 45 the second digit is zero and the third
digit is 57, whereas at 21 the second digit is 37. Both roots
actually occur among the critical roots. This destroys a strategy
that counts only reciprocal leading pairs and assumes even full
valuation. The *full* normalized valuation is nine, after checking
all eight eligible split roots and excluding every other factor.

**The trace obstruction at the endpoint is necessary, not sufficient.**
The claim “\(\ell_1\) and \(\ell_2\) never share a nonidentity
odd-order root” is false: \(2\) has exact odd order 1755 modulo
3511, and both finite sums vanish there (also at \(2^{-1}=1756\)).
Nevertheless at \(e=0\) the actual divided lifts have nonzero
second digits 3409 and 51. This is why the weighted trace alone
cannot decide higher depth. A third-digit witness at a different
\(e\) for this same prime is detailed in the strategy note.

**Large above-root selectors cannot be replaced by the terminal band
alone.** For every fixed \(\varepsilon>0\), there are only
\(O_\varepsilon(X/\log X)\) roots \(s\in[X,2X]\) whose square lies
in the complete-log leading band of *any* prime \(p\ge X^\varepsilon\).
This is a bound on eligibility, even before the tail tests. If
\(p^{a+1}-p^a\le s^2<p^{a+1}\), then \(p^{a+1}\le 8X^2\),
so only \(O_\varepsilon(1)\) exponents \(a\) need be examined.
For each \(a\), \(p\ll X^{2/(a+1)}\), and the permitted root
interval has length at most \(p^{(a-1)/2}\) by subtracting its
two square-root endpoints. Counting primes with the elementary
Chebyshev upper bound gives
\(O_a(X^{2/(a+1)}/\log X)\) intervals, each containing
\(O_a(X^{(a-1)/(a+1)})\) integers. Multiply and sum over \(a\).
In fact \(a=1\) cannot occur at an integer square, since
\((p-1)^2 < p^2-p < p^2\). The bound applies in particular
to strict-Q3 roots in this interval. It says nothing about
smaller primes, wider bands or genuinely global squareclass proofs.

Arithmetic replay:
`python3 Yamamura/Research/check_complete_log_tail_depth.py`.
