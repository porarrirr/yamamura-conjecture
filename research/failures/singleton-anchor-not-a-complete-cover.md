# One lower root recovered by the first jet is not a complete cover

[#849](https://github.com/porarrirr/yamamura-conjecture/pull/849) recovers
an exact lower root on the saturated part of the lower norm where
the first directional jet is a unit. It is invalid to assume
this part is the entire lower norm, even at a strict-Q3 prime square.

At actual $q=5$, $n=25$ and $p=31>n$, the lower norm has valuation 2
and the actual lower contact polynomial modulo 31 has two distinct roots.
Thus the first derivative coefficient is zero modulo 31. Working just
with the invertible first jet would omit all of $31^2$. In this example
the higher-rank algebra and the independent integer upper resultant both
exclude an upper contact; that exclusion does not follow from the failed
singleton test.

The same higher-rank replay includes an explicitly synthetic composite
carrier on which a double lower contact does have an upper companion at
101 and does not have one at 151. This distinguishes an omitted carrier
from a carrier rigorously classified as private. See
[the binomial-cover replay](../strategies/binomial-contact-cover.md).
