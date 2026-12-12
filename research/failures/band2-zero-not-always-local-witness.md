# A genuine Band-2 zero can remain locally square

Affected obligation: the remaining actual odd-square
arithmetic in [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1).
The auxiliary assertion that a zero of the standard
Band-2 residue is automatically nonsquare locally
is false on the original constant-one harmonics.

At the actual strict-Q3 degree \(n=1895^2=3591025\)
and \(p=11\), the leading band is 2 with \(a=6\),
and the unique stationary residue is \(-2\).
The first divided digit is zero. The exact
Teichmüller depth of \(11^6F_n\) there is two,
with divided residue 7. The rational
discriminant valuation is even, and its
normalized unit is 9 modulo 11. The local
discriminant is therefore square. The same local
squareclass persists at \(n\cdot11^{2h}\) by the
exact prefix stability; infinitely many of those
degrees are strict Q3.

This is not a conjecture counterexample:
already at the seed degree, \(p=109\) gives
the ordinary Band-2 nonresidue. The improved
zero-lift test is a sufficient witness search,
not a proof that all its outputs will
be nonsquare.

Replay `python3 Yamamura/Research/check_band2_zero_digit.py`;
derivation and the full wild-depth rules are in the
[Band-2 zero-lift note](../strategies/band2-zero-fresh-digit.md).
