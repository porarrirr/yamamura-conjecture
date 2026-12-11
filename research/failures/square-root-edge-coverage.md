# Exact square-root edges do not select a prime for every odd square

Refs #1 and square-root-edge.md. The proposed pointwise criterion
would require at least one of (s−1)/2 and (s+1)/2 to be a prime power.
CRT gives a progression of odd s with s≡1 mod 15 and s≡−1 mod 77.
Then (s−1)/2 is divisible by 3 and 5, and (s+1)/2 by 7 and 11.
Every sufficiently large strict-Q3 block has a root in this fixed
progression because the root interval has length ≍sqrt(N). This defeats
both exact edges at all depths, before any sign condition. More
generally for any finite set of odd h, choose disjoint pairs of odd
primes away from 2 and impose s≡∓h at each corresponding pair to
preclude s=2p^m±h. This does not refute the discriminant conjecture.
It means improving a finite offset list alone cannot prove a uniform
selector. Moving offsets with pointwise character control, or a
different global argument, remain required.

The stronger claim that the **whole** two depth-2 bands always contain
a negative unit also fails. For the strict-Q3 prime square n=83²=6889,
the primes in the combined bands are exactly 41, 43 and 47.
The actual angular representatives are 33 mod41 =19², 1 mod43,
and 25 mod47 =5². All are nonzero squares, not unresolved zeros.
For comparison, depth-1 Band 2 at p=2339 gives representative 1443,
a nonzero nonsquare: this is a failure of the fixed-band selector,
not a counterexample to discriminant nonsquareness.
Replay the exact full-interval enumeration and alternate witness
in the strategy's Python checker.
