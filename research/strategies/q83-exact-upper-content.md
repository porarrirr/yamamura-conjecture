# Checkpointed unreduced upper quadratic content at 83²

Refs #1, #660, #671, #674, #721 and #723. Mathematical
exploration. Keep the fixed target and verifier untouched.

At n=83² put A=L F_n. The actual upper relative norm to
E=Q(sqrt(−83)) is alpha=a+b omega, with
omega=(1+sqrt(−83))/2 and integral a,b. The earlier modular
gcd certificate #721 deliberately did not construct these
unreduced coordinates. It cannot decide their primitive
content; reducing modulo the lower norm can omit primes
outside the cross-layer gcd.

The exact replay first multiplies the two halves of the
order-83 kernel over Q(zeta_83). In the last multiplication
only complementary residue classes mod 83 can reach the
invariant coefficient row in Y=X^83. Its extraction via
one carry per nonzero class is the #671 method, with blocked
products as in #723. Save this exact row before the next
projection. In the degree-41 final norm, no full last
product is needed: compute only coefficients 0,1,g of the
cyclic convolution, with g a generator mod83. Subtracting
one common offset to reduce modulo Phi_83 leaves the two
quadratic coordinate differences unchanged. The quadratic
periods satisfy eta_square=omega−1, eta_nonsquare=−omega,
giving (a,b)=(c0−c1,c1−cg). Save these before the terminal
checks. The terminal gcd is native FLINT integer arithmetic.

The earlier unrestricted final convolution exceeded memory;
another process was lost with no terminal result. The first
checkpointed attempt used a nonexistent directory and ended
after the high segments before it saved the row. The
corrected replay creates the checkpoint parent and is
run in a dedicated worktree. A saved checkpoint is a resume
aid, not a replacement for an independent fresh computation.
For a fresh replay, specify paths that do not yet exist.

The corrected full replay **passes**. The coordinate bit
lengths are 33896177 and 33896175. Their exact gcd is 1.
The upper rational norm has 67792354 bits, the independent
lower norm 816773 bits; their rational gcd is 1. Both
norms have residues (3,2) modulo 5, respectively. The
high segments, saved carry row, low half, complementary
half and final coordinates completed at 254.56, 291.73,
396.78, 462.44 and 492.73 seconds, respectively. Final
completion was 505.13 s, peak 4705268 KiB.
Every prime of even residue degree is thus excluded
from the upper packet. Indeed even
residue order mod 83 means a quadratic nonresidue mod83,
hence inert in E; the upstairs residue degree has the same
2-part. An inert prime dividing the norm would make both
coordinates vanish modulo that prime. The only ramified
degree prime 83 and the prime 2 are units by the maximal
denominator monomial. Combining this with the order-41
exclusion of #674 and the no-order-jump bound of #660 gives
only f=1 upstairs: the divisors then split at 83². The
lower fully split condition was checked independently in
#723 (content 1 plus the odd moments with the lone rational
p=3 candidate independently excluded). In particular **every prime divisor of either actual norm
splits fully at its own conductor**, and no prime occurs
in both packets. Since each relative quadratic content
is 1 as well, any positive depth above a fixed rational
prime is confined to one quadratic branch in one packet.
Multiple odd contacts inside a single branch are not
excluded by this argument. These are support statements
at 83², not a general noncancellation theorem.

Use the pinned helper:

    git show 5548c68e8543ab396a3666d4a6a2a6a2fdbace30:Yamamura/Research/check_exact_upper_primitive.py >/tmp/yam-q83-base.py
    python3 Yamamura/Research/check_q83_stage_content.py --base /tmp/yam-q83-base.py --row .lake/q83-new-row.hex --coordinates .lake/q83-new-coords.hex

The helper's git blob is checked. Ten small independent
finite-field resultants check the exact upper norm, and the
lower norm is a direct exact cyclotomic resultant, not taken
from the upper calculation. The q=7 small control compares
the whole upper norm to an ordinary integer resultant and
checks the saved-coordinate replay. Lean checks the finite
order elimination, not the numerical norms or all number
field implications.
