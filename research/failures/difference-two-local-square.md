# A difference of 2 modulo 4 is not a local nonsquare test

For the actual constant-one truncated logarithm of degree 7129²,
take p=28517. Its two stationary roots 9056 and 1540 are both on
the same quadratic branch in the lower conductor, with exact depth
one at each and no contact in the upper conductor. The branch
valuation difference is 2 modulo 4, but after removing p² the
normalized critical resultant is 12686 modulo p, a nonzero square.
The critical resultant and discriminant have the same squareclass.
This refutes any local exclusion based on the difference alone.
It does not refute rational nonsquareness: p=29 independently gives
a nonresidue unit, 18. The same failed exclusion holds even in
the q=17 mod 24 family: q=21569 at p=172553 has exact branch
depths (2,0) and square unit 92761, with an independent nonsquare
unit at 13.

See the exact grouped and scalar replays in
`python3 Yamamura/Research/check_joint_collision_support.py` and
[the proof note](../strategies/joint-quadratic-collision-support.md).
The remaining joint obstruction requires simultaneous control of the
defect supports of both orientations and of shared odd layer primes.
