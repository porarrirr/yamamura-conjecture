# Three actual collision sites jointly pass both old Hasse signs

Scope #1 comment 7649517443. Combines and strengthens the local
obstructions in #756, #758 and #759, using the exact-constant-one
Yamamura polynomial. The three marked collision sites are not
asserted to exhaust the complete collision set. A separate
nonsquare unit proves this is not a counterexample to the
Yamamura conjecture.

## Exact constructive odd square

Use the CRT root class s≡K mod M with

    K = 11119682142588319881194177366432206922787803033204093513829016402424939859052335
    M = 12324622458253392926197726684768986827201827841895543066467346675899363349023640.

Define s as the least integer in this class with s² strictly
larger than the largest of the lower endpoints below. Set n=s².
The following exact integer inequalities hold; the right endpoints
are strict.

| p | exact interval for n |
|---:|:---|
| 2 | (3·2^480626/2, 7·2^480626/4) |
| 59 | (503·59^81701, 504·59^81701) |
| 131 | (3826·131^68333, 3827·131^68333) |
| 211 | (2966·211^62247, 2967·211^62247) |
| 179 | (2·179^64222, 3·179^64222) |

The square is odd, has 480627 bits, and is prime to the four
odd primes. Its unsigned big-endian SHA-256 is
`0507a2d5813c2d1fac920d8322ac8ef3745f6ceb133337235f960cb0e977088d`.
The interval was found by intersecting real log intervals;
neither any floating-point value nor an external search is
used in the replay.

### CRT compatibility

The original #758 and #759 template degrees have different
residues modulo the common 11 part of their finite periods.
Keep the #759 square-root class modulo 227985784010710,
and the #758 square-root class modulo the 11-free lcm of
the two verified split-contact periods and 179·178. The
common factor of these two retained moduli is 10 and both
roots are 5 modulo 10. Choose s≡1 modulo 11. The new
class preserves every leading-grid root in the three sites.
This changes the regular unit at 131 from 46 to 94;
the 59 and 211 regular units remain 40 and 143.
The independent p=179 seed uses only n mod 178 and stays 159.
The exact finite periods are verified by modular powering
rather than assuming that the original long polynomials
repeat coefficient by coefficient.

## Complete local data on the three marked primes

The leading short harmonic digits are respectively 8,29,14.
After excluding the noncritical identity, the complete gcds
with the critical divisor are one irreducible quadratic at 59
and a pair of linear factors at each of 131 and 211. All
contacts have depth one over their unramified residue fields.

| p | critical contacts and conductors | divided digits | regular / singular / full units | full Hasse pair |
|---:|:---|:---|:---|:---|
| 59 | X²+20X+17, order 145 | 5+12X | 40 / 34 / 3 | (−,+) |
| 131 | 58,9; orders 5,65 | 68,103 | 94 / 61 / 101 | (−,−) |
| 211 | 188,36; orders 5,105 | 7,15 | 143 / 105 / 34 | (−,−) |

All three LCM-cleared critical-product valuations are exactly two, and all three normalized full unit classes are squares. At each tame prime p the unscaled rational discriminant has valuation 2−a(n−1), where p^a is the maximal p-power at most n, which is even. The split labels at 131 agree in
Q(sqrt(5)), and the labels at 211 are opposite; both have
chi(2)=−1. Thus both actual shared-odd compensating channels
of #758 coexist with the genuinely mixed nonsplit involution
of #759, which is invisible in the three quadratic fields
of conductor 145. Unlike simply putting these channels into a
formal profile, the prescribed product of the actual two signs
over these three sites is exactly **(−1,+1)**.

For the split pairs of depth one, the first sign is
chi_p(−singular unit); the other is multiplied by chi_p of the
product of (1−root). Those relative factors are + at 131 and
211. At 59 the single unramified quadratic contact has trace
determinant character equal to the discriminant character
of X²+20X+17 times the angle's norm character. Scaling by p
gives the extra chi_59(−1), and the relative factor is
chi_59(38)=−1. All regular trace blocks are unit, and the total
singular dimension and valuation are both two, so there are
no extra cross signs. The common LCM unit does not affect
these signs or the local determinant class. These claims
concern the actual full local trace forms, not just the
individual singular factors.

At 179 the independent Band-2 normalized unit
(2^n+1)/3 is 159, a nonresidue. The actual polynomial
is therefore rationally nonsquare despite the marked
three-place pattern. No assertion is made about the
joint two signs over any *other* collision primes.

## More than one prescribed degree

This same signed local profile occurs on a set of positive
lower relative density of square roots in the class K modulo M.
Indeed, keep the three indicated leading second digits, the
parity of the 59 leading exponent (needed only to keep its
exact divided digit coordinates), the Band-2 condition at 179,
and strict Q3. The size conditions are open in the logarithmic
torus with coordinates log_2 n mod 1, log_59 n/2 mod 1, and
log_p n mod 1 for p=131,211,179. They are interior at the
explicit degree. Integer root congruences preserve the short
critical grids and all regular remainders; the second digits
and the exponent parity preserve the normalized lifts. Near
returns of the continuous log flow to a smaller open
neighborhood have bounded gaps in its compact closure. Each
return gives a fixed-width favorable log interval of square
roots; applying the fixed CRT class then gives a fixed positive
fraction below every sufficiently large cutoff. This uses no
logarithmic independence. The separate 179 obstruction is
preserved as well.

## Replay and threshold that remains

    python3 Yamamura/Research/check_joint_three_collision_signs.py
    python3 scripts/verify.py

The exact checker reconstructs the degree from integer
endpoint powers, the CRT progression and square root; computes
both geometric remainder routes at all three sites; and
evaluates the lifted sums and the independent angular seed.
Lean checks the relevant primes, CRT residues, Euler units
and sign multiplication. Field identifications, the large
integer depth checks and torus recurrence are not formalized
in the theorem. This excludes explanations that treat the
marked three channels as globally incompatible without
coupling them to the actual *remaining* collision primes.
Proving an incompatibility over the entire collision set,
or finding an outside obstruction at every prescribed
degree, remains open.
