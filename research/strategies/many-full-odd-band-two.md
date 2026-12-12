# Arbitrarily many actual full odd valuations, even alongside local matches

Scope #1 comment 7649985106. Uses #759–#761 and differs from
packet-rank results #595/#739/#741: the certified odd valuations
are of the **full discriminant** at specified independent
rational sites, not just in one of several conductor factors.
Does not prove a witness at every prescribed degree.

## Unbounded total odd support

For every positive k and finite pool S there are k distinct
fixed primes p_i outside S and a positive-lower-density set of
actual strict-Q3 odd-square degrees, in a root progression, at
which all p_i have odd full rational discriminant valuation.
Their cleared critical-product valuations are exactly one.
The construction can be combined with any prescribed finite
number of actual Band-3 pair sites from #761. It can also keep
the entire already verified marked-site template of #759 or
#760 unchanged, including its old Hasse match, all using
the fixed constant-one polynomial.

Choose the primes p_i≡3 mod 8 in a fixed proportional interval
about x/2.5 at a common strict-Q3 real reference x, by the prime
number theorem in a fixed progression. If combining with Band 3,
choose those auxiliary primes proportionally about x/3.5 per #761.
Take x large enough that a fixed small proportional interval I
about x is inside every relevant leading band and strict Q3.
Keep the entire prime pool within a factor of two. The actual
leading Band-2 polynomial is H_2=X(X+2)/2; its unique nonzero
root −2 is not 1 for these large primes, and has odd order
since both (−1/p_i) and (2/p_i) are −1 and p_i≡3 mod 4.

Choose a common reference second digit m in I. For each prime
p=p_i the normalized value at the Teichmüller lift of −2 modulo
p² depends only on m=floor(n/p^(a−1)) whenever a≥2 is the maximal
power exponent. As m stays in (2p,3p), the first residue
vanishes and every next term increments the divided digit by
y^j/j modulo p (y=−2). For a gap g<p between zero digits,
the cleared partial-fraction numerator has degree at most g−1
and is nonzero by evaluation at any of its distinct poles.
Thus at most g−1 starting indices have both zeros at gap g.
Count small successive gaps by summing up to H, large gaps by
p/H; with H≈p^(1/3) each root forbids only O(p^(2/3)) indices.
This is the same exact degree bound as #761. A common m avoids
all these zeros and any fixed number of the analogous Band-3
zeros when x is sufficiently large. No character equidistribution
for the divided digits is needed.

Take D the lcm of all the indicated root orders. It is odd.
No chosen prime divides D: orders divide their own p−1 and
the pool is within a factor of two, where divisibility of
another p−1 would force an even prime. Choose s≡0 mod D,
odd s, and s≡1 mod each selected prime. For n=s² in this
class, every stipulated root is stationary and the p_i do
not divide n. Return simultaneously to the log windows of
the reference m+1/2 to retain the exact second digits.
The windows are interior and bounded-gap torus returns,
then a fixed-width subinterval, give positive lower relative
density in the root progression as in #761. At each p_i
the complete critical contact consists only of −2 and is
depth one. Thus **the full** cleared critical product has
valuation one there and the rational discriminant has
valuation 1−a(n−1), which is odd. There is no other conductor
contribution at that prime. In particular this is an actual
full Galois discriminant obstruction, not just a sign probe.

For a quantitative consequence, choose x=Theta(k³) from the
appropriate geometric reference sizes, retaining the fixed
proportional margins. This is enough for the O(k x^(2/3))
bad-index bound and the fixed-progression prime count.
The CRT modulus is x^O(k). Choose a base dyadic shift T0
of order k log x, so an eventual reference-relative interval
of width c/x gives a square-root interval longer than the
modulus. Pigeonhole on k prime log clocks (and any fixed extra
clocks) with box side 1/Q, Q=O(x log x), and step T0 yields
a good shift at most T0 Q^(k+O(1)). It follows that
log log n=O(k log k) on the constructed sequence. Thus
the number of distinct *full* odd valuations is
Omega(log log n / log log log n) there. No claim of above-degree
valuations for these Band-2 witnesses, or density-one in all
odd squares, follows.

## Retain actual matching collision templates

For example, preserve the root progression and all open size
windows of #759 (square at 59 with old signs (−,+), and
an outside nonresidue at 47), or #760 (square and the two
old product signs on its three marked sites, outside 179).
Choose x in late inner reference windows of that template,
available with bounded log gaps. If M0 is the fixed old
root modulus, choose the new p_i in the reduced progression

    p_i ≡ 3 mod 8,
    p_i ≡ −1 mod oddPart(M0).

Then each (p_i−1)/2 is coprime to M0. By taking the new
primes large they do not divide M0, so the added s≡0 mod D
and s≡1 mod p_i constraints are compatible with the old
root class. The zero-gap union bound works in the smaller
fixed proportional reference window, and joint log recurrence
preserves all old exact local data. Therefore even on those
actual marked matches there can be arbitrarily many separate
odd-valuation witnesses. This does not assert that the
marked sites exhaust any degree's complete collision set.

## One compact exact example

The verifier supplies one actual odd square with five full odd
valuation primes 76091,76099,76123,76147,76163, five separate
locally square Band-3 collisions (the marked sites of #761,
with paired Hasse product (−,+)), and a further nonresidue
unit at 76159. Use the stated root progression K modulo M,
reference m=212992, and explicit integer T in the verifier.
Let X*=(2m+1)2^(T−1), take the first root s in that CRT class
strictly above sqrt(X*), and set n=s². The verifier bounds
every |T log 2−e_p log p| by 1/(32m) using a rational atanh
series with a proved elementary tail. The CRT rounding is
strictly smaller than the margins. Thus it certifies a
particular actual integer degree via compact powers, without
materializing its enormous expansion. At the five odd sites
the divided digits are 42219,75561,59473,57530,68095.
At every marked square collision both divided digits and
the regular sign are checked, as is the outside Band-2 seed.

    python3 Yamamura/Research/check_many_full_odd_band2.py
    python3 scripts/verify.py

Lean checks the algebraic unique root and the finite prime
and lift checks. The integer certificate uses exact Python
arithmetic. The full critical reduction, finite-field
zero-gap count and analytic recurrence are written proof.
The central missing step remains a witness for every
prescribed strict-Q3 square, not merely rich variable-degree
families with known obstructions.
