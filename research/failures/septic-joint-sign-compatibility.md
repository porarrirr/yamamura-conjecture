# A joint compatibility barrier and compact-row support at 953²

Refs #1, #625, #689, #693, #703, #706, #712, #716–#719. Exploration, no fixed endpoint or graph change.

Let q=953, n=q²=908209, A=L_n F_n, and put

    B(Y)=q L_q + sum_{j=1}^q (L_q/j) Y^j,
    W_B=Res(Φ_q,B).

A rational prime p>n at which the order grows by q upon passing from
q to q² has the following property: a primitive q²-contact z forces a
B-contact at y=z^q, with the same labels in every subfield of Q(ζ_q).
Indeed X^q−y is the minimal polynomial of z over the field containing
y. All q coefficients of A in the short basis must vanish, and its
constant coefficient is B(y) times L_n/(q L_q), a p-unit. This is a
constraint only when the relative Frobenius has order q. It does not
apply to a split lift.

## Short Cauchy route to the established support cut

The full relative-growth exclusion for q² is already an implication
of #625's Euler bound, so the compact-row computations below are not
a new proof of that whole sector. There is a direct constant-free
argument that also clarifies what the compact calculations certify.
For a q²-root with irreducible relative degree q over y=z^q, all
homogeneous coefficients with exponent c=1,…,q−1 vanish:

    R(c) = sum_{j=0}^{q−1} y^j/(qj+c) = 0 .

View R as a rational function of c and multiply by ∏_j(qj+c).
The numerator has degree ≤q−2 since ∑ y^j=0 at a primitive qth
root. The q−1 distinct values c above are all nonpoles for p>q².
The numerator would be zero, but at c=−qj it is
y^j∏_{k≠j}q(k−j) ≠0. This uses no constant term. For p≤q²,
the first harmonic digit has degree <q, which already excludes the
relative-degree-q root. Thus at every prime away from q the upper
packet support is confined to ord_{q²}(p)=ord_q(p).

More generally the same Cauchy argument excludes full binomial
fibres of length M whenever n=Mv, y≠1 with y^v=1, and M≥v.
In the borderline case M=v the geometric sum drops the numerator
degree by one. For n=q^(2a), the effective Frobenius kernel of a
primitive q^(2a)th root must therefore have size ≤q^(a−1);
equivalently v_q(p^{ord_q(p)}−1)≥a+1 at above-degree support primes.
This is consistent with the stronger general Euler capacity bound
in #625, and emphasizes that the open prime-square sector really is
the split lift, not the entire congruence class modulo q.

## Exclude the odd nonsplit lower type from the short row

At the primes marked by #718 the lower residue degree is 1 or 17.
For order 17 the vanishing of B would force both trace moments
Tr_{K/K^H}(B(ζ_q)) and Tr_{K/K^H}(ζ_q B(ζ_q)) to vanish at the
fixed-field place, where H has order 17. As in #716, p then divides
both rational moment norms. The exact norms have 77,690 and 77,551
bits; their gcd is 1. Thus even without testing high primes one
excludes an upper contact at every marked order-17 prime whose
relative lift grows.

## Certify complete coordinate support of the simple row sector

Write J=W_B Tr(1/B) and J_X=W_B Tr(X/B) over the primitive lower roots.
These are exact integral cofactors; J differentiates Res(Φ_q,B+T) at 0.
At an unramified prime dividing W_B but not J, exactly one geometric root
has positive depth: otherwise every summand in J vanishes. This root
has residue degree one and equals J_X/J modulo that prime. The ratio
assertion follows by dropping all zero terms in both cofactor sums.

The integer replay computes W_B twice, by a direct resultant and by
cyclic product doubling (the replay offers an optional comparison); the result has 1,316,826 bits.
It lifts the cyclic inverse of B modulo powers of 2, starting from the
inverse of its monomial mod 2. Newton inversion doubles precision in the
ring X^q−1. Subtracting the trace of the identity component leaves the
primitive trace. A signed representative is reconstructed at precision
greater than twice the triangle bound (q−1)(sum coefficients)^(q−2).
This computes J and J_X over the integers, not just modulo a probable
prime. If S is the part of W_B coprime to J, one verifies R=J_X/J
satisfies R^q=1, R−1 is a unit, and B(R)=0 modulo S. All R^i with
1≤i<q then give a complete splitting of Φ_q modulo S, since their
differences are pairwise units modulo every prime in S.

The integer-index identity 2ij=i²+j²−(i−j)² permits computing A(R^i)
by one cyclic chirp convolution. Their product is the lower critical
resultant modulo S. The computation never constructs the full
lower packet norm.

The exact additive-pencil collision gcd is 1907. The short row at
1907 has two geometric roots (polynomial X²+859X+285), not actual
primitive upper contacts. Remove the full 1907-part of W_B. On
the remaining S there are two independent conclusions:

* The lower packet has rational norm coprime to S (computed by
  the root-coordinate convolution), independently excluding
  even the weak combination of a lower contact and a zero of
  the constant row at every p>n.
* The next homogeneous row, with denominators qj+1 for 0≤j<q,
  is a unit at the unique possible B-contact, since its value at
  R, after clearing only its own denominators, has gcd 1 with S.
  Hence no relative-growth upper contact is possible above n,
  already using only two coefficient rows. This certificate
  remains valid even if all other residue rows of A are changed;
  unlike the Cauchy argument it does not need their form. The
  weak lower/constant-row separation also survives any change
  preserving those two polynomials.

The optional all-prime-complement cross replay finished in
375.95 s with cyclic product doubling for the preliminary norm;
the direct-resultant implementation has a slower first step.
The two exact short controls q=29 and 41 independently compare
chirp evaluation with an ordinary lower resultant (gcds 1 and 83).
None of these tests applies to a split lift with just one upper
root in a fibre, which need not force either row to vanish.

## Kummer and rational residue classes are independent

A possible shortcut is that the seventh-degree mark should force
(2/p)=−1, which would align it with a #717 scalar content prime.
This does not follow from the probe's quadratic characters and
cyclotomic conditions. For the probe of #718, the seven conjugates
of β have odd dyadic depth at different places, so their Kummer
classes are independent. The classes of their ratios form the
six-dimensional even subspace. The Kummer splitting field of these
ratios has over Q group (C2)^6 ⋊ C7, with maximal abelian subfield
E (the cyclic generator has no fixed vector on the even subspace).
In particular its intersection with Q(ζ_(8q²)) is exactly E.
At a prescribed compatible rational Frobenius residue class modulo
8q², the seven-branch character constraints alone permit every
Kummer fiber element, regardless of (2/p). This is a finite Galois
compatibility claim, not an assertion that any of these primes
has a harmonic contact.

The exact controls p=945377, 916787, 994933, 928223 are above n,
are 1 modulo q but not q², and run through 1,3,5,7 modulo 8.
For the probe ratio σ⁴β/σ⁶β each has a nonzero character word.
The folded lower harmonic gcd is 1 in all four cases. Thus they
are compatibility examples, not witnesses. The missing step has
to constrain actual contacts, rather than assuming alignment of
the independent probe and rational signs.

### Explicit joint model of the two Hasse signs and both content conditions

Here the local valuation assignment is synthetic, but the prime and all
root/character labels are exact. Let p=10898509=12q²+1 (5 modulo 8),
take a primitive qth root r=7005553, and assign depth one just to r and
r³ in the lower packet, with divided units 1 and 2. These are in opposite
quadratic rows and distinct septic columns, 0 and 1. Assign divided or ordinary unit 1 to the whole first quadratic row,
and unit 2 to the whole second quadratic row. Every upper value is
an inactive square unit.

The rational normalized unit has character that of 2^476, a square,
hence the local determinant is square. The quadratic row valuations are (1,1), unchanged
by the lower packet switch. Dividing by p gives square angular units
1 and 2^476 in the two rows, exchanged by switching. The resulting formal
content p is 5 modulo 8 in both orientations. The probe word is
(1,0,0,1,0,1,1); the septic pair is marked in one orientation and not
the other. The unweighted Hasse sign is negative because 2 is a
nonresidue and −1 is a residue. Multiplication by 1−z changes that sign
because (1−r)(1−r³) has negative character. Inactive units interact
with both depth-one lines and so do not change these Hasse signs.
This exhibits the pair (−,+) together with local squareness, the two
mod-8 quadratic content tests and their local square-unit conditions,
and the switched septic mark in the fully
split relative sector.

It also satisfies every pairwise-translate Hilbert word of #706.
Index the lower roots by the exponent in the generator 3, so the
depth-parity word e has ones at 0 and 1 and the angular word u_j is
j mod 2. Since p≡1 mod4, the self word at shift k is
u_k+u_(k+1)+u_(-k)+u_(1-k)=0 modulo 2. Mixed and upper words vanish
because every upper value is a square unit. Thus adding these
translated **pairs of actual-value squareclass constraints** to
the formal model does not by itself contradict the parity pattern.

This is a refutation of a **compatibility-only** contradiction, not a
harmonic collision or a counterexample to Yamamura. It does not assert
all cyclotomic-unit probes or the actual harmonic coefficient relation.
The actual F_n gcd is checked separately.

### Include all the shifted cyclotomic-unit equations of #689

The explicit prime above illustrates the model but does not pass all
the additional fixed-unit tests: at exponent 4 its (1−z⁴) two-root
word is positive instead of negative. The following separate
Chebotarev construction supplies a prime that does pass them. No
harmonic root is asserted at either prime.

Let K=Q(ζ_{q²}), and index the primitive lower roots by 3^j, identifying
opposite roots for the character of 1−ζ^a when −1 is square.
Thus there are 476 lower bits. Take the Kummer extension over K
generated by the square roots of these lower units/uniformizers,
along with sqrt(2) and sqrt(−1). At any rational prime completely split
in K, the Frobenius vector consists of actual quadratic characters at
a chosen prime of K. The three verified sample primes
10898509, 58125377, 65391049 split in K and are 1 modulo 4.
The exact span of their cyclic rotations in the 476 lower bits
plus the rational bit of 2 has rank **477** over F₂; the −1 bit is
zero throughout. In particular the alternating word u_j=j mod 2
with nonsquare 2 occurs in their span. Frobenius is additive in
this elementary abelian extension, so this word is an actual group
element, not a list of independent congruences assumed realizable.

The septic probe ratios can be appended independently even when
these fixed-unit characters are specified. The seven conjugates of
β have valuation 1 at the seven respective primes over 555941 in
E, since its odd norm is that prime to exponent one. This parity
distinction survives in K, unramified there. The classes of the
ratios inject into the even parity vectors at those primes. But
all 1±ζ_{q^j}^a, 2, and −1 are units there. Hence the squareclass
subspaces have zero intersection over K, and the two Kummer
extensions are linearly disjoint over K. The seven translated
ratios span the even dimension-six space (their step is 2 in
the cyclic septic index), so any even septic character word, in
particular (1,0,0,1,0,1,1), can be imposed independently.
Chebotarev in the Galois compositum over Q supplies arbitrarily
large rational primes that split in K with a place having the
combined specified vector. At that place p≡5 mod8.

At any such prime apply the two-site synthetic model, now selecting
exponents 1 and 3. The alternating lower uniformizer word gives
opposite characters at the pair after **every** multiplicative
shift. Also 2 is a square modulo q, so 1+ζ^a=(1−ζ^{2a})/(1−ζ^a)
has trivial character throughout this lower word. The degree-prime
unit correction in #689 is + (L/q²=568 mod q, a square), φ(q)/2 is
even, and μ(q)=−1, μ(q²)=0. Hence the required lower minus and
plus products and upper products are exactly reproduced. The upper
packet has no assigned odd depths, so upper fixed-unit words are
positive. The same two original Hasse signs, quadratic contents,
septic switch and pairwise translates from the model above persist.

This is an obstruction to combining these **necessary sign
conditions alone**, even with all shifted uniformizer tests.
It does not establish the existence of any two genuine harmonic
contacts. The nontrivial remaining input must constrain the actual
coefficient values, not only their abstract admissible signs.

## Replay and boundary

    python3 Yamamura/Research/check_septic_compact_row.py
    python3 Yamamura/Research/check_septic_compact_row.py --cross
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Lean 4.36 checks the cofactor trace gate and coordinate identity,
the Cauchy pole identity, and the chirp and squareclass-word
identities (4196 ordinary verifier jobs, both kernel replays,
eight harness tests). The number-field support bridge and
large-integer arithmetic are separate. The remaining obligation
is to exclude cancellation **within the lower packet** or at
a truly split upper lift, or to obtain an actual odd rational
valuation or nonsquare unit from a differently marked prime.
