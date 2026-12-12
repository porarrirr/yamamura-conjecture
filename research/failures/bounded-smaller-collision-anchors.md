# Looking for a smaller complete matching anchor

Aim: find an actual strict-Q3 odd-square degree below 231² giving
the local-square and Hasse-pair (-,+) auxiliary configuration,
with sufficiently small conductors to close the entire support.

The low-prime screen reaches all 27 such square roots through 231
and treats degree primes separately. The only matching supported
profile is 231; 111² had an unsupported nonidentity degree-prime
fibre under the restricted #846 helper. An independent exact
Eisenstein-basis replay at p=37 rejects 111² as an all-site match,
corroborating #704: the lone tame root is 26, each of its 37²
lifts has depth one and divided unit 27; the total cleared valuation
is 1369 and the normalized unit is 11 under p² scaling. The helper
also finds an already nonsquare collision at 115²/p11, 117²/p11,
and 225²/p1621.

The other 22 degrees with supported data have a nonmatching
**below-degree** sign product. This does not reject their
**all-prime** sign product; further collisions could change it.
No above-degree absence is inferred from the lower screen, and
this is not an all-site exclusion for every root less than 231.

Replay the controls and optional `--ramified` screen in
[the modular-anchor note](../strategies/modular-anchored-collision-cut.md).
The next useful step is a prime-unbounded cut of omitted large
packets at 231², not a larger bank interpreted as complete support.
