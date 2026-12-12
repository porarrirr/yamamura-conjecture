# Full multiquadratic corestriction becomes trivial in higher rank

Refs #1, #839, and the companion composite-diagonal-antitrace
strategy. Rejected auxiliary claim: the composite simultaneous
anti-trace detects a depth-one singleton as in two quadratic
pools, or at least detects some nonsquare collisions when more
pools are used.

The obstruction is stronger than repeated singleton multiplicities.
Where \(F/K\) splits, write \(R=t_1(B-D/B)\). The numerator
\(B^2-D\) is itself a quadratic norm for the Hilbert symbol,
so the symbol reduces to \((D,t_1B)\). If some quadratic
field splits, corestrict by choosing that split branch in every
simultaneous-conjugation pair. For at least three pools all the
resulting powers are even. Where no field splits, the nonsplit
unramified quadratic over \(K\) contributes equal bits at an
even number of places, even at an odd degree prime. The 2-adic
and infinite places are square for the strict-Q3 discriminant.
The fully descended invariant is thus identically trivial
for three or more distinct degree primes, even at genuine
multi-contact primes.

An actual simple control is \(n=165^2=27225,\ p=181\):
the full stationary gcd is \(X-132\), the root has order 3,
and the divided depth-one digit is 73. The vanished probe
does not reflect the rational odd valuation. The computation
checks that local depth, not an artificial branch example.

With two pools the odd passive multiplicity survives and
gives the exact Frobenius-filtered pair of Hilbert symbols
in the companion result. To extend beyond two pools one
must change the projection rather than just search more places.

Replay:

    python3 Yamamura/Research/check_composite_diagonal_antitrace.py
