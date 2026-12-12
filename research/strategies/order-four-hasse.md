# An actual order-four Hasse match invisible to quadratic mod-four depths

Scope #1 comment 7649877269. Builds on #719/#752/#756 and the
saturated-band reduction #765. This is an actual marked-site
obstruction, not a claim about the whole collision set.

Use the odd square n=s² in the exact checker (1513 bits) with
p=77479. The 59/131/211 examples #759/#760 gave a mixed
quadratic orbit and split pairs. Here p has leading digit 5,
and the complete critical contact consists of **one irreducible
degree-four orbit** from H_5/X. Each geometric point of the
orbit has depth one. Its exact root order is

    d = 1126123570770837015
      = 3·5·13·37·149·349·3001497721.

The integer construction has n divisible by d, coprime to p,
in strict Q3, and floor(n/p^92)=387397, floor(n/p^93)=5.
Indeed the degree-four factor is

    X⁴+19371X³+25828X²+38742X+5

over F_p, irreducible and with exact order d checked by
modular powering. All quadratic subfields of Q(ζ_d) split
at p, since p is a square modulo each prime factor of d.
Nevertheless the order mod d is four, not one. The
local unramified residue degree in every quadratic
projection out of this orbit is still four; in each
quadratic field the two branch depths are (4,0) up to
label, by the residue-degree norm formula. Both vanish
modulo four and there is no difference-two mark in any
quadratic projection. This is stronger than a defect
with branch depths (2,0).

The two-digit calculation in the unramified quartic
gives the divided digit with coefficient vector
(44456,29471,4049,67246), of norm 33230. All other
geometric critical values are units. The regular
norm part is 77338 and the full normalized unit is
40789, a quadratic residue. Thus the **cleared critical
valuation is 4** and the unscaled rational discriminant
has even valuation 4−93(n−1) at p; it is locally square.

The full Hasse signs are **(−1,+1)**. For a check via
#765, the whole quartic is the contact polynomial, so the
leftover resultant has square character (only X and the
scalar leading factor, over an even regular dimension).
The unit at g(1) is 6468, a nonresidue. The script also
computes the actual rank-four finite trace Gram with the
first unit digit as weight, and with the weight multiplied
by (1−X). Since the depth is one and the singular dimension
is four, the parity of the cross signs with the regular unit
block is zero. Both calculations give the displayed pair.

The actual discriminant is nonsquare at a **different**
prime 97: its leading digit is 2 and its normalized unit
(2^n+1)/3 is the nonresidue 56. Neither a failure of the
Yamamura conjecture nor a count of all collision primes
is claimed. In particular a global test cannot treat the
absence of quadratic difference-two marks as the absence
of actual local contributions to the Hasse products.

## Infinite recurrence

Let M=lcm(p(p−1),d,97·96)=270826880945795426088414240.
Keep the square root congruent to s modulo M. This
preserves the exact critical order test, the p- and
97-residue classes of n and the complementary resultant
remainder: X^M=1 in the nonzero-root part of H_5(X−1)g,
verified directly. The constant root X is harmless.
Preserve the first two p-digits, require the p leading
exponent ≡1 mod4, and preserve the first 97-digit and
strict Q3. Because the lift has order d with p^4≡1 mod d,
the p^(a−1) argument equals the old lift, and only the
same 387397 normalized terms are needed modulo p².
At 97 the Band-2 value uses n mod96.

These are open log windows, interior at the explicit
degree. The torus with coordinates log_2 n mod1,
log_p n/4 mod1 and log_97 n mod1 admits arbitrarily late
bounded-gap returns on the reference orbit. Taking a
smaller interior interval about each return and applying
the fixed root CRT gives a positive lower relative density
of actual odd-square roots in this class. No independence
of reciprocal logarithms is assumed. All these degrees
retain the local square and old pair at p, invisible
quadratic mod-four degrees, and the separate 97 witness.

## Replay

    python3 Yamamura/Research/check_order_four_hasse.py
    python3 scripts/verify.py

The exact replay checks all primes in d by trial division,
quartic irreducibility and root order, complete critical gcd,
two regular remainder computations, two normalized evaluations
in the quartic lift, direct finite trace Gram determinants
and the outside residue. Lean checks primes p,97, product d,
quadratic Euler splitting and the exact angular markers; it
does not kernel-run the large normalized sum or recurrence.
A complete global contradiction at every degree is still open.
