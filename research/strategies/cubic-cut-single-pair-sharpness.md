# Sharp cubic cut for one total paired prime at conductor 127

Refs #1 (scope comment 7566964258), #473, #490, #491.
The actual obstruction below is conditional on a pair accounting for
all odd ideal support (or, more weakly, all other projected depths
being even). It does not follow solely from uniqueness of a marked
summand in the faithful gamma equation.

Use the joint cyclic degree-18 CM field E of #491, let sigma be
the generator induced by 3, and let F be the real cubic fixed
field of <sigma^3>. The prime 2 splits fully. For the actual
oriented alpha of #491, all Q3 n=127^(2h) give the labeled word
modulo 8

    y = (3,7,5,5,3,1,3,7,5,3,3,5,1,7,5,3,3,1).

Thus beta=N_(E/F)(alpha) is totally positive and its three
dyadic unit residues modulo 8 are the products over labels
modulo 3, namely (5,5,1).

## 1. Exact narrow class certificate

The conductor-127 cyclic cubic has discriminant 127^2: the
only ramified prime is 127 and its inertia has order three
and tame different exponent 2. The Minkowski bound is
(3!/3^3)*127=254/9<29. Among rational primes up to 28 the
split ones are precisely 2,5,19 (power test p^42=1 mod 127).
All others are inert and their prime ideals are already
rational principal ideals.

Let eta_0,eta_1,eta_2 be the three Gaussian periods of
g=3 and the subgroup of order 42. In this period basis
the vectors (-44,-33,-35), (-31,-31,-27), (-11,-9,-9)
have norms 2,-5,19, respectively. Their cyclic conjugates
generate every ideal over the three split primes. This
proves class number one, without requiring that the period
basis itself be used as a maximal integral basis: the
elements are integral and the norm determinants are field
norms. Independence of the three periods follows from the
single cyclotomic relation whose coefficient at exponent 0
is nonzero.

The period element (99,131,81) has norm -1 and second
elementary symmetric coefficient -49209. Its conjugate signs
cannot be all negative (then all pair products are positive),
and hence exactly one is negative. The three cyclic shifts
have all three single-negative signatures. Therefore the
sign map is onto, and Dirichlet's unit theorem implies
that every totally positive unit is a square. Together with
class number one, every totally positive element whose ideal
has even valuation at every place is a square. The actual beta
cannot be such an element, by its dyadic unit pattern.

## 2. Actual exclusion inside the single-pair scenario

Suppose a split rational prime p supports exactly two odd
E-places of alpha, with labels i,j, and i=j modulo 3.
In F their valuation parities cancel at the same place.
If all other E-valuations are even, every valuation of beta
is then even, contradicting section 1. More generally, this
p must be accompanied by odd valuation at some place of F
over a **different** rational prime, hence by other odd
E-support. If the rational norm is square, the total odd
F-support contains at least two places, since all residue
degrees in the cubic field are odd.

Of the 144 nonconjugate pairs from #491, exactly 36 are
same-cubic-label pairs. This is an exclusion for a single
**total odd-support prime**, not an unconditional deletion
from #491's list: other odd-support primes may have zero
faithful gamma summand yet nonzero cubic valuations.

## 3. The complementary pairs really fit the abstract data

Every one of the remaining 108 nonconjugate pairs can occur
for an abstract integral element T in E with dyadic word
exactly y mod 8, and rational norm p^2 for infinitely many
split primes p. Write k=j-i. For odd k prime to 3 the map
x_l -> x_l x_(l-k) is an 18-cycle on the modulo-8 unit group
and its image consists exactly of even-parity tuples in each
of the two squareclass bits. The total product of y is 1,
so solve x_l x_(l-k)=y_l. For even k prime to 3 there are
two 9-cycles; the product of y on each is 7. Replacing y
by -y makes both products 1 and gives the same solvability.
This uses the order-two modulo-8 unit group, not division
by 2 in a group algebra with repeated factors.

Lift x by CRT to an integral element prime to 2. Choose a
degree-one prime ideal P in its principal ray class modulo
8 O_E, with generator pi having residues x. The ray class
theorem and Chebotarev give such primes unboundedly; prime
ideals of larger degree have zero density. Then
T=pi*sigma^k(pi) in the odd k case, and the negative of that
element in the even k case. It has exactly the two
specified relative odd labels, and N(T)=p^2 (E is CM and
has even degree). The minus sign does not change the
support or norm. Applying the full Hilbert product
formula to T reproduces every dyadic probe equation of
#491, including the ordinary unit equation, because its
entire unit word modulo 8 is the same. Thus those joint
equations alone cannot exclude the six surviving translation
orbits under single total support. This is not a realization
by actual harmonic factors.

Replay `node Yamamura/Research/check_cubic_cut_single_pair.js`.
It checks the integer Gauss-period norms and unit
signature determinant, independently reproduces the modulo-8 word
using X^7+X+1, and checks all 153 unordered pairs (including
nine conjugate pairs). The relevant Gauss and class-field
theory bridges are written proofs, not kernel checks. See
[global class field theory and Chebotarev](https://math.mit.edu/classes/18.785/2018fa/LectureNotes28.pdf)
for the ray-class existence input.
Lean 4.36.0 compiles `Yamamura.Research.CubicCutSinglePair` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (18,254 build jobs; kernel replays of `Yamamura.Research.CubicCutSinglePair` and `Yamamura.Target`; import/axiom audit clean).
Next: look for the additional actual constraint on the
surviving cubic-crossing odd support, or an independent
rational witness. A general multiple-support exclusion
remains open.

## Lean verification status

`Yamamura.Research.CubicCutSinglePair` compiles under Lean 4.36 and is kernel-checked: the cyclic cubic norm factorization `x³+y³+z³−3xyz = (x+y+z)(x²+y²+z²−xy−yz−zx)`, its second factor as a half sum of squares hence nonnegative over ℝ — the total positivity input, pair partition arithmetic, and dyadic word parity. Registered as graph node `cubic-cut-single-pair-input`. Class number one, full real unit signatures, and actual cubic-crossing control remain unformalized.
