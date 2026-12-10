# The inert inverse-Frobenius unit rule is not a universal selector

Consider the \(v=1\) inverse-Frobenius rule at Band 3 of
[the signed contraction strategy](../strategies/signed-frobenius-collapse.md).
For a negative witness the norm order is \(A=2A_0\) with
\(A_0>1\) and \(A_0\mid(s^2+1)/2\).
If \((s^2+1)/2\) is prime, then \(A_0=(s^2+1)/2\), so
\(p\ge s^2+2\): the required Band-3 prime cannot exist at any depth.
For example \(s=29\) gives \(n=841\) in strict Q3 and the prime 421.
This rules out using that rule alone, not nonsquareness at 841.
The same order argument with \(A\mid s^2+3\) rules out the \(v=3\)
inert branch when \((s^2+3)/4\) is prime and \(s\ge5\).
The genuine strict-Q3 degree \(25\) misses both of these branches
but has a separate nonperiod certificate from #590.

There are also two quantitative shallow-depth restrictions.
Eligible depth-one primes in \([X,2X]\) number
\(O(X/(\log X)^{5/4})\); moving depth-two primes of order index
\((p^2-1)/T\le L\) yield \(O(L^3)\) pairs \((s,p)\) in that
dyadic range. These are different quantifiers, not a complete
exclusion of middle periods. At deeper levels the actual anchors
prove infinitely many odd-square witnesses, including prime squares.

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1).
Exact replay: `python3 Yamamura/Research/check_signed_frobenius_collapse.py --limit 8000`.
