# Odd quotients obstruct an arbitrary-band mixed support cap

Rejected extension of #513 (target/#1): in every fixed odd-prime
leading band, sufficiently many distinct prime divisors in a conductor
or exact prime-support block force its actual local norm to be square.
The first version of #514 had the wrong band-3 coefficient at p=19;
it did not establish the conjectured obstruction. #515 independently
corrected the coefficient and gave actual p=19 and p=29 examples.

The corrected condition in #514 is p=1 mod 9, (13/p)=-1, and
3 not a cube in F_p, holding for a set of primes of density 1/18.
For each such fixed p, there are strict-Q3 odd squares that are
locally square at p but have an individual nonsquare conductor and
a nonsquare exact support block with arbitrarily many distinct primes.
The actual harmonic quadratic has opposite norm signs on the two
nontrivial translates of a cubic orbit; finite differences repeat
instead of becoming nilpotent. This does not affect the genuine
2-primary support bounds, and says nothing about the existence of
witnesses at other primes. See the [proof and exact replays](../strategies/frobenius-inversion-support.md).
