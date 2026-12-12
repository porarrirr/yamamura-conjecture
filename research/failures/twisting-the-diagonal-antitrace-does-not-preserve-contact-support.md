# Same-norm diagonal anti-trace twists need not preserve stationary support

Rejected claim (target exploration, strict Q3): in a degree with three
distinct prime factors, a nonlinear norm-one twist of the quadratic
anti-trace can restore sensitivity at an actual singleton while
automatically keeping every negative rational bit on the stationary
support of the harmonic polynomial.

The first half can occur; the second fails. At n=165² take the same
fields as in #841, and twist by V/σ(V) with V=1+t1+t2+t3. This turns on
the singleton p=181, but also turns on p=199 with zero critical
resultant valuation. All extra signs are exactly the ordinary rational
Hilbert word (D,199)_p. For an arbitrary twist (not just this choice)
the new word differs by (D,N_{F/Q}V)_p. Ignoring the twist's own
prime factors is thus an invalid inference from the global parity.
This is not a counterexample to the predicted discriminant
nonsquareness; the extra location is locally nonsquare in its unit.

The identity, hypotheses, precise test, and reproducible finite-field
code are in [the strategy note](../strategies/norm-fibre-antitrace-rigidity.md).
First unresolved goal: find a new descent or a pointwise support
selector that is not simply a same-fibre change of anti-trace.
