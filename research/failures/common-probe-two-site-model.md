# Two sparse sites fit the common-probe rows even with empty samples

Exploration on target; see the paired [sampler note](../strategies/silent-parity-sampler.md)
and #693, #695, #730, #731. This is a **binary local model**, not
actual harmonic support, an actual prime construction, or a refutation
of Yamamura. It rules out one specific inference about the method.

At 113² let R=F2[T]/(T^56-1), S=F2[T]/Phi_7^8, and D=1+T^8.
The two actual known lower-only primes leave the filtered lower row
A=0xca8581987ca18b and zero upper row, by #731. A is a unit in S.
The sample real labels are 0,...,7. Model two new split sites:
each has exactly one odd lower branch at label 0; the upper has
exactly one odd real branch, at label 8 for the first site and 9
for the second. Neither upper branch meets the sample. The two
negative-exponent upper multipliers in the convolution convention
are B1=T^-8, B2=T^-9. Their sum is a unit in S because 1+T is.

The two filtered lower words

    L1=B2 A/(B1+B2),    L2=B1 A/(B1+B2)

in S are both units, satisfy L1+L2=A and B1 L1+B2 L2=0.
They lift to projected words in R satisfying exactly the same
identities, since the image of D maps isomorphically onto S.
They can even arise abstractly from a circular-unit difference:
3^12=2 modulo 113, so the angular word of 1+z is the difference
of the uniformizer word under the shift 12, by (1-z^2)/(1-z).
The shift operator H=1+T^12, up to a unit translate, is invertible
in S. Lift (DH)^-1 L_i to R and multiply by H for the assigned
angular words. They have even augmentation, as required by the
norm +1 of this real unit. (Its real signs at z^j, 1<=j<=56, are
(-1)^j.) This is an algebraic consistency calculation, not a
claim that the resulting uniformizer words occur at actual primes.

The local square and the original two Hasse tests alone impose
no contradiction on this binary example. In the formal split
local description at p=1 mod 4 each site has two depth-one lines
and all other depths zero. Choose the normalized angular bits on
the two odd-depth lines to sum to 1 at the first site and to 0 at
the second; give the even-depth lines the same total bit as the
odd-depth lines. Thus the determinant is locally square at both
sites. The unweighted Hasse bits are (1,0): with two odd lines,
the tame formula at p=1 mod 4 gives just their angular sum. The
weight 1-z changes the two bits by the sum of its bits on the
marked lines. Set that weight-sum to 1 at the first site and 0
at the second, choosing the marked upper weight to match the
assigned lower one. The upper weighted bit is not the angular
profile of the lower-field common probe, so the projected equations
did not specify it. In the abstract data, the remaining unmarked upper
lifts can preserve the relative uniformizer relation: the sum of
their weight bits together with the marked one is prescribed by
Norm(1-X)=1-Y, and the inverse fibre takes the same bits. In
particular the total product of the weights is square. The
weighted Hasse bits are then (0,0), giving precisely the two
aggregate signs (-,+) on the two collision sites. These assignments
do not verify other translated probes or arithmetic conditions on
actual roots or harmonic values.

More translates or products of the **same circular units** cannot
give a second independent primitive equation in this setting. For
any a, the real normalization of (1-z^a)/(1-z) differs from the
cyclotomic quotient by a root of unity (irrelevant at the odd split
primes). Its angular profile is (1+T^log_g(a)) times the same
uniformizer profile, up to the consistent shift convention. Since
H is a unit in S, this is a **site-independent** multiple of the
1+z angular word. Constants contribute only the trivial frequency.
A new independent probe therefore needs different arithmetic, for
example an S-unit with a controlled odd auxiliary norm.

The point is that two sites may cancel their **weighted** upper
words while each bare upper word is non-silent and has odd total.
Even an exact zero sample at every candidate prime cannot
justify adding the bare words before the angular convolution.
A further condition must use more arithmetic or relate the
angular profiles at the different actual sites. An isolated
odd valuation may still exist (and is known at this degree).
The exact binary replay is the default run of
Yamamura/Research/check_silent_parity_sampler.py.
