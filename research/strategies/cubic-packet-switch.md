# Mark a prescribed conductor in the full discriminant norm

Refs #1, #715, #716, #717. Exploration, fixed endpoint and graph unchanged.

## Statement

Let n=s² be a strict third-binade-quartile odd degree
(6M<4n<7M, M its largest power of 2). Let f be a squarefree
divisor of n admitting a primitive cubic character with 2 in its
kernel and 3 outside. Write E for the real cyclic cubic subfield
of Q(ζ_f), σ for the action of 3, and A=lcm(1,…,n) F_n.
Assume β in E generates an odd power of just one dyadic prime
and has no other prime support, as in #715 for f=31,91,223.
There is **no restriction on the other prime divisors of n**.

There are two specified cubic lifts D_0,D_1 of the same full
rational discriminant squareclass and a fixed ratio C of conjugates
of β such that, for some odd p not dividing f,

1. p splits in E and ord_f(p) is odd;
2. exactly one of the two lifts has a negative marked Hilbert
   product at p against C;
3. the actual conductor-f packet has a nonconstant valuation-parity
   vector at the three places of E over p. In particular p has a
   genuine harmonic contact at conductor f, not merely another
   conductor sharing the same cubic field.

If the rational discriminant is square, the marked lift has exactly
two odd cubic branches there. The f-packet itself can have one or
two odd branches (not zero or three). If it has one, other packets
must contribute odd rational parity at the same p. These are
necessary conditions, not a claim that cancellation is impossible.

## Proof by changing just one conjugate

For each j>1 dividing n, let A_j=A(ζ_j). Put
C_f=N_{Q(ζ_f)/E}(A_f). Put into R the product of the relative
norms down to E at all other j divisible by f, and the rational
norms as scalars at j not divisible by f. Define
D_0=C_f R, D_1=σ(C_f) R. The factors are nonzero and totally
positive: pair complex conjugates in each relative norm, since E is
real. If W is the full cleared critical resultant, both rational
norms are W V², with V the product of the rational scalar packets.
The equality holds even if the factors share primes. The rank-one
change has quotient D_1/D_0=σ(C_f)/C_f, so every other conductor
cancels from the comparison, not from the full discriminant.

The dyadic profile of C_f is (5,5,1) modulo squares in some
cyclic order, by the inverse-pair calculation below. In particular
the quotient has exactly two 5-classes and one 1-class. Take C to
have odd valuation at one 5-place and the 1-place by choosing
opposite conjugates of the one-prime element β. Hilbert bilinearity
and the unramified quadratic character of a 5-class over Q₂ imply
that the product of (D_1/D_0,C) over 2 is negative. At infinity
all symbols are positive. Hilbert reciprocity forces a negative
odd-prime product for the quotient.

Away from 2 the probe C is a unit. At an inert rational prime,
conjugates of β have the same residue-square character by Frobenius.
At p|f the primitive cubic character gives total ramification and
conjugates again have the same residue character. Neither type
can contribute. At a split p not dividing f, even ord_f(p)
makes all relative norm valuations of C_f even. Thus the forced
prime has the stated split and odd residue degree, even if it
divides n outside f. The local quotient valuation vector is the
difference between the rotation of the f-packet vector and that
vector itself. A negative symbol against the unit C makes this
difference nonzero modulo 2, proving nonconstancy and genuine
f-contact. Bilinearity says the two full lifts have different
local product signs, so one is marked. If its rational valuation
is even, its nonzero valuation-parity vector has weight two.

## Dyadic calculation and higher odd degrees

For any odd prime ℓ, replace cubic by the cyclic degree-ℓ subfield
of a primitive character of conductor f, with χ(2)=1 and χ(3)≠1.
If ℓ≡3 mod 4, the switching argument still works. Here are the
dyadic details (the cubic case is ℓ=3).

Let H be the character kernel and η_i be the sums of ζ_f^a on
the ℓ cosets indexed by successive powers of 3. The primitive
Gauss-sum orthogonality calculation yields

    sum η_i = μ(f),
    sum η_i² = (1+(ℓ−1)f)/ℓ,
    sum_{i<j} η_i η_j = (ℓ−1)(1−f)/(2ℓ).

Indeed the middle expression expands as sum_{h∈H} c_f(1+h)
with c_f the Ramanujan sum. The trivial character term is μ(f)²,
and the ℓ−1 nontrivial terms are f, since every nontrivial
character power is primitive and even. The last identity follows
by squaring the first. All period residues at 2 are bits, since
2 splits in E. They cannot be constant: their sum is odd so they
would all be 1, but then the pair-product sum would be odd for
ℓ≡3 mod4, whereas the integer displayed above is even because
f≡1 mod 2ℓ. For ℓ=3 this yields exactly one 1.

Writing x=z^(M/4), the six dyadically relevant terms for F_n
give b(z)=M F_n(z)z^(−M) ≡
1+2(x^(−2)−x²)+4(x^(−3)+x^(−1)+x) modulo 8. Multiplying
b(z)b(z^−1) gives 1+4(x³+x^−3+x⁴+x^−4) modulo 8.
Each relative orbit contains inverse pairs; its norm is 1+4u
up to a square, with u=sum(x³+x⁴) over the whole orbit.
At conductor f this is η_i+η_(i+1) modulo 2, since 2 is in
the kernel. The quotient of rotated and unrotated profiles has
bits η_i+η_(i+2). This difference is nonconstant: shift by 2
generates the cyclic orbit for odd prime ℓ, and a constant
difference can only be zero as its total is even. The two
marked lifts argument follows as in the cubic case; the even,
nonzero parity vector now has two or more odd branches rather
than necessarily exactly two.

For fixed E one may dispense with the S-unit assumption for
all sufficiently large n in the covered degrees. The prime-ideal
theorem in the Hilbert class field supplies a degree-one prime
in the inverse ideal class of a chosen dyadic prime, over some
p0 in (n/2,n]; degree>1 ideals contribute O(sqrt(n)) up to a
field-dependent constant. Take β generating the product of the
two ideals. This adds only one possible odd support p0 to C.
Since F_n normalized by p0 is X^p0 modulo p0, every relative
and rational norm in D_i is a unit with square residue by pairing
inverse roots (the clearing scalar is raised to an even power).
The quotient is square at p0 and its symbols are positive,
so p0 cannot be the forced prime. This is a fixed-field cutoff,
not one uniform in f. The same argument works with an explicit β
of odd dyadic depth and a single prime support p0 in that strip.

## A degree-seven example with no cubic character

Take f=953, which is 2 modulo 3; its cyclotomic field has no
cubic subfield. The order-seven character has 2 in its kernel
and 3 generates its quotient (3 is primitive modulo 953).
Let η_i be the seven periods labeled by 3. The explicit probe

    β = −3 + 2η_3 − 2η_4 + η_5

has signed rational norm 4,447,528 = 2³·555941, and reduces to
zero at exactly one of the seven dyadic places. The odd factor
555941 is prime and exceeds n/2 at the strict-Q3 n=953²=908209.
It splits in E and is harmless by the monomial argument above.
The marked prime has order 1 or 17 modulo 953.

At or below n the f-packet degree test leaves 39 order-one and
84 order-seventeen primes. Only p=1907 has a contact. Its two
primitive roots 1461 and 1094 are distinct, both depth one
(divided digits 551 and 404 in the normalization pF_n), and
lie in the **same** septic branch (label 1 with primitive
reference root 4). Their contribution is zero modulo 2 in that
branch, so this prime is unmarked by every unit probe ratio,
in either orientation. Thus the switching argument forces an
additional contact at a marked rational prime **above 908209**.
It does not show the latter prime has odd rational valuation.

At 1907 the upper conductor cannot meet the harmonic polynomial:
its residue degree is 953, while the harmonic digit has degree
476. Removing the two lower contacts from G_n=(X^n−1)/(X−1),
the regular unit times the two digits reduces to 313, a square.
The full local valuation is 2 and the discriminant is locally
square there. For the two tame trace forms of #693, their signs
at this place are respectively (−,+): with two odd lines the
unweighted sign is the quadratic character of −551·404, and
weighting by 1−z introduces the character of
(1−1461)(1−1094). This is a single collision, not a statement
about the signs at all primes. #717 independently checks this local pair
and shows the two contacts have opposite labels in the quadratic field,
whereas they have the same label in the septic field. #717's independent
19-adic nonsquare already certifies this degree; the new claim here is the
existence of another, above-degree marked prime, not a first proof at this
specific degree. It may still have odd ideal contributions that cancel.

## Mixed-radical actual control

For n=(3·223)²=447561, the cubic f=223 switch forces p>n with
p≡1 mod223. To exclude p≤n for this designated packet, the
possible residue degrees are 1 and 37. Remove the initial
monomial from H_b, where b=floor(n/P) and P is the top p-power;
a contact has residue degree at most b−1. The 82 remaining
degree-one and 194 degree-37 cases have gcd(H_b,Φ_223)=1.
The GCD checks are on the f packet (not a scan for a witness
over all conductors). The relative sextic shifted trace test of
#716 then excludes order 37 at every odd prime: the first
three integer trace norms have GCD 8. So the marked prime
actually splits completely in Q(ζ_223), though not claimed
to split at any higher conductor. This anchor has 3 in its
radical, so the primitive-radical cubic hypothesis of #715 does
not apply to it. The forced lower packet could still cancel
against another packet, or between different cubic branches.

## Verification and next obligation

    python3 Yamamura/Research/check_cubic_packet_switch.py
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Python/FLINT verifies the explicit probe norms, normalized
dyadic profiles and arbitrary cubic-sector backgrounds, the
276 mixed-anchor and 123 septic-anchor below-degree gcds, three
sextic trace norms, and the septic collision's depth and exact unit. The Lean/Mathlib 4.36 ordinary verifier passed (4196 build jobs,
both kernel replays, and eight harness tests). The
Lean module checks the Boolean dyadic switch, marked product
difference and two-branch parity, as well as cancellation of
the unchanged background and invariance of a cubic norm under
rotation. The number-field reciprocity and prime-ideal parts
are written mathematics, not claimed in Lean. Mathematically
the next step is to ensure noncancellation of the marked
branch at the rational prime, or to obtain a second mark that
contradicts the compatible two-branch pattern. This draft does
not disprove that pattern or the user's simultaneous global
square/sign conditions.
