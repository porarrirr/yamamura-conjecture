# Four explicit valuation-one primes at 57² and 81²

Scope #1 comment 7649928867, strengthening the existential
absolute support result in #755 (immutable a6e345783b77148948a3607dedce737f5d2e5d28).
No target, graph, route or verifier changes.

| n | conductor | prime p>n | sole critical root mod p | lift mod p² | divided digit |
|---:|---:|---:|---:|---:|---:|
| 3249 | 19 | 1796147 | 279807 | 2773195567250 | 948917 |
| 3249 | 9 | 16438141 | 12624702 | 264486347933938 | 7411614 |
| 6561 | 729 | 1288873 | 29372 | 1497613744960 | 176404 |
| 6561 | 729 | 14391919 | 10647741 | 102139718845283 | 7888371 |

The exact critical gcd over F_p is a single linear factor in
each case, with the stated root's exact order equal to its
conductor. The critical derivative has simple roots mod p
because p>n, so this is one ordinary double root in the
reduction of F_n. Its unique order-preserving p² lift has
F_n-value equal to p times the indicated nonzero digit.
All other stationary factors are p-units, and the leading
coefficient and all clearing constants are p-units. Thus
here the unscaled rational discriminant itself has valuation
exactly one, not just parity one after clearing.

Equivalently each prime gives an actual local inertia
transposition: factor off the single quadratic Hensel
component of F_n at its double residue root. All other
factors split after an unramified base extension, and
cross resultants are units. The quadratic component has
discriminant valuation one, hence is ramified at odd p and
its inertia swaps just those two roots. This is a written
local consequence, not an additional kernel assertion.

At 6561 the two located primes lie in the *same* packet,
conductor 729. The seven other packets in the independently
completed #755 all-prime audit each retain a nonsquare part
above n, and all conductor supports are disjoint. Thus the
number of distinct above-degree odd full-discriminant
valuations at 6561 is **at least nine**, improving eight
while explicitly locating two. At 3249 the two locations
are part of the earlier at-least-eight result. This does
not address all degrees.

## Discovery and verification scope

The discovery computed the exact sixteen packet integers for
the two degrees, used a prime sieve through 20,000,000, and
took block gcds against products of the candidate primes
p>n with p≡1 mod the conductor. The split condition is valid
for those packets by #755's complete support certificate.
Those are the only hits in the stated selected lists; absence
from a list is not a global minimum or complete factorization
claim. The delivered proof checker does not need the discovery
scan, the huge norm integers, or even #755 for its four
individual valuations: it uses a fresh full critical gcd
and two independent evaluations modulo p². The above-nine
deduction does use the independent #755 all-prime result.

    python3 Yamamura/Research/check_private_prime_locators.py
    python3 scripts/verify.py

Python verifies deterministic primality by trial division,
the complete gcd, the exact orders, and the normalized value
by ascending reciprocal sums and an independent Horner pass
whose inverses are lifted from the first digit. Lean checks
primes and the displayed order/lift arithmetic. It does not
kernel-compute the full p² sums or inertia factorization.
