# Actual failure of angular rescue in the 7-only inert sector

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7569409153)),
#396/#493/#496/#497 and the
[partial-inversion jet reduction](../strategies/partial-inversion-jets.md).
The earlier actual failure in #496 occurred under full inversion.
This one occurs when Frobenius fixes the 3-power coordinate and
inverts the 7-power coordinate. It refutes the auxiliary claim
that **every** marked prime in this more narrowly defined inert
sector gives a rational local nonsquare. It does not refute
above-degree-only or split-only rescue.

## Exact marked pair and two opposite angular outcomes

Take \(p=36847\equiv55\bmod63\), \(m=15914\).
In the short log \(H_m=\sum_{j=1}^m X^{j-1}/j\bmod p\),
the complete stationary part for the degrees below is
\[
 S=X^2+11812X+22966.
\]
It is irreducible, and its root has order \(441=9\cdot49\).
Here \(v_3(p-1)=2,\ v_7(p+1)=2\); thus the Frobenius at
the actual stationary orbit fixes the primitive ninth root
and inverts the primitive 49th root. At the associated
\(63\)-root \(w=z^7\) the two real periods \(\eta,\sigma\eta\)
are \(22410,31817\), with \(b_2\)-values \(4887,25980\)
for the \(b_2\) of #496. The quotient has negative symbol
at \(p\). In the inert orientation this is exactly the
residue character of the actual probe \(\xi/\sigma\xi\),
since the finite residue-field norm is the character transfer.

\[
\begin{array}{c|c|r|r|r|r|r|c}
a&b&e&r&\text{complement}&\text{stationary norm}&
          \text{product}&\text{rational local class}\\ \hline
130&102&64&14093&12561&6977&15931&\text{square}\\
869&36&194&8324&22070&8181&4370&\text{nonsquare}
\end{array}
\]

Both \(n=3^{2a}7^{2b}\) are exact Q3 odd squares, and in
both the unique stationary orbit has degree two and depth
one. Here \(e=\lfloor\log_p n\rfloor\),
\(r=\lfloor n/p^{e-1}\rfloor-mp\), verified by integer
division, and the first normalized coefficients in the
quadratic orbit are respectively \((9204,1349)\) and
\((7070,4733)\). In the square row the paired partial
jet digits of the actual \(P,D\) are \((13963,18067)\),
and the scalar \(R,R',R''\) digits are
\((28005,15824,31181)\), independently giving depth one.
The rational valuation is even in both rows. The marked
prime is a successful **angular** witness only in the second.

## How to reproduce without constructing a degree-\(n\) polynomial

All possible active conductors divide \(3^{10}7^6\) here,
independently of the sizes of \(a,b\): the residue degree
is at most \(\deg H_m=15913\), and is a multiple of
\(3^{\max(v_3(d)-2,0)}\) and of
\(2\cdot7^{\max(v_7(d)-2,0)}\) when \(7\mid d\).
Hence one exact finite-field gcd of \(H_m\) with
\(X^{3^{10}7^6}-1\), computed by modular powering,
suffices to verify \(S\) for both seeds.

For the complementary unit, normalize \(H_m\) to monic
and write it \(S H_0\). Its leading coefficient would
be raised to an even exponent in the complementary
product. On \(H_0\), compute \(G_n/S\bmod H_0\)
using the remainder of \(X^n-1\) modulo
\((X-1)H_0\), then divide by \(X-1\) and invert \(S\).
On \(S\) use
\(G_n'/S'=n/(X(X-1)S')\). The two finite resultants
give the table. Frobenius permutes the nonsingular roots
in the normalized harmonic reduction; its extra monomial
factor has odd order and is therefore square.

For the stationary unit modulo \(p^2\), let \(z\)
be the unramified lift in the quadratic quotient and
\(w=z^{p^{e-1}}\). Only denominator indices \(k p^{e-1}\)
survive, \(1\le k\le mp+r\). Grouping the \(k\)'s in
blocks of length \(p\) gives the exact formula
\[
 \sum_{i=1}^m\frac{w^{pi}}{i}
 +p\left(\sum_{i=0}^{m-1}w^{pi}\right)
     \left(\sum_{j=1}^{p-1}\frac{w^j}{j}\right)
 +p\,w^{pm}\sum_{j=1}^r\frac{w^j}{j}\pmod{p^2}.
\]
The constant is zero modulo \(p^2\) because \(e\ge2\).
Reduce the geometric exponents modulo 441, divide the
computed nonzero coefficients by \(p\), and take the
quadratic residue-field norm. The discriminant scale
\(p^{e(n-1)}\), the factor \(n\), and the discriminant
sign contribute no squareclass for these odd squares.
Run `python3 Yamamura/Research/check_partial_inert_squareclass.py`
with python-flint 0.9 and SymPy 1.14; Lean checks the
finite symbol arithmetic, not the full field reduction.

Each behavior occurs infinitely often. Fix \(a\) at its
seed and preserve \(n\) modulo
\(T=p\,\operatorname{ord}(X\bmod (X-1)H_m)\), with
the order in this finite unit group. Its 7-valuation is
at most 6: the nilpotent unit kernel is a \(p\)-group
and each residue-field order divides \(p^f-1\) with
\(f\le15914\); the 7-adic valuation is zero for odd \(f\)
and \(2+v_7(f/2)\) otherwise. Thus a progression in \(b\)
through the seed keeps \(n\bmod T\) (both seed 7-powers
are far above the stable range). Along that progression
the two logarithmic phases return to the strict Q3 and
\(m,r\) windows arbitrarily often. The stationary norm
does not see the parity of \(e-1\), because the two
power choices at the orbit are Frobenius conjugate.
This is failure of a **local shortcut**, not a square
rational discriminant.

## At 36847 changing the dyadic-unit probe cannot remove the obstruction

This example saturates the whole available **2-unit,
square-rational-norm** probe space, not just the particular
contrast used to find it. Let \(E\) be the real cubic of
conductor 63, \(L=E(\sqrt{-7})\), and \(b_i=\sigma^i b_2\)
as in #496. First, \(E\) has odd narrow class number:

* The conductor-discriminant formula gives discriminant
  \(63^2\), so the cubic totally real [Minkowski bound](https://www.jmilne.org/math/CourseNotes/ANT301.pdf#page=71) is
  14. The only prime ideals of norm at most 14 are the
  three split places over 2 and the totally ramified places
  over 3 and 7: 5, 11 and 13 are inert by the conductor
  characters. The ramified ideal classes have order
  dividing 3. The element \(1+\eta\) of norm 8 has
  dyadic valuation pattern \(1,2,0\) up to order, so its
  principal-ideal relation kills the depth-one prime
  in the ordinary class group modulo 2; its conjugates
  kill the other dyadic prime classes. Thus the ordinary
  class group has odd order.
* The unit \(3+2\eta\) has norm \(-1\). The roots of
  \(X^3-21X-28\) lie in the three disjoint intervals
  \((-4,-3),(-3/2,-1),(5,6)\); their signs under
  \(3+2X\) are \(-,+,+\). Its rotations give every
  sign vector, so narrow and ordinary class numbers
  agree.

The valuation-parity map from totally positive 2-units of
\(E\), modulo squares in \(E\), to the three binary dyadic
coordinates is injective. Indeed an even ideal is the
square of an ideal that is narrow-principal by oddness;
after dividing by the square of a positive generator one
has a totally positive unit, which is square by full
signatures. The \(b_i\) realize a basis of these three
parities (each has one odd valuation, at a different
dyadic place). A totally positive 2-unit with square
rational norm has even parity word, so its class is a
product \(\prod_i b_i^{c_i}\) with \(\sum_i c_i=0\bmod2\).
In particular **every** 2-unit probe \(\delta\) in \(L\)
of square rational norm has its \(\beta=N_{L/E}\delta\)
in this two-dimensional space.

The paired dyadic classes of the actual oriented norm
are equal for the real-silent family. As a result, its
total dyadic Hilbert bit for \(\delta\) only depends on
\([\beta]\); in the \(b_i\) coordinates the bit vector is
\((1,0,0)\) from the exact dyadic calculation of #496.
At the unique active inert \(E\)-label over 36847 the
three residues of the conjugate \(b_i\) are
\((4887,25980,10645)\); their negative-character bits are
\((0,1,1)\). These two vectors differ by \((1,1,1)\) and
therefore give **the same functional** on even parity
classes. Finite-field norm transfer and depth one give
the latter vector as the local signed column of the
actual oriented norm at 36847.

Consequently for every such probe the whole dyadic
contrast is already matched by this single inert column,
even in the seed where the rational local discriminant
is square. All other signed columns together have zero
total for this probe space. This does not assert that
they are individually trivial, or that no other prime
could witness the rational nonsquare. It rules out
escaping this obstruction merely by choosing another
2-unit of square rational norm in the same oriented
field; a route using probes with controlled odd-place
support or independent rational angular information
would need a new argument.

## Allowing one neutral odd place does escape this column

The 2-unit saturation is a genuine constraint, not an
obstruction to *all* reciprocity probes. For the first
seed above, an explicit escape is
\[
 \rho_0=\eta+18+3\sqrt{-7},\qquad \rho=\rho_0/\sigma\rho_0 .
\]
Its norm to \(E\) before taking the ratio is
\(c_2=\eta^2+36\eta+387\), of rational norm
\(54004672=2^6\cdot843823\), with \(q=843823\) prime.
Thus \(\rho\) has norm 1 over \(\mathbb Q\), and its
only possible added odd support is \(q\).
At the seed \(n=3^{260}7^{204}\) the exact inequalities
\(q^{50}<n<2q^{50}\) hold. The oriented harmonic norm is
locally square at every place above such a leading-band-1
prime: after dividing out the largest denominator power,
each critical value reduces to a monomial in an odd-order
root, hence is a square. The remaining clearing scalar
is raised to an even exponent in the full retained
oriented product (there are \(2b\) odd-degree pure-7
pushes and all pushes also involving 3 have even degree).
So the added odd support has trivial reciprocity
contribution.

In the dyadic label order used above, \(c_2\bmod64\) is
\((24,35,56)\), giving rotation bits \((0,1,1)\) against
the actual duplicated norm word \((7,5,7)\). The ratio
\(\rho\) thus has a nonzero total dyadic bit. At the
actual inert 36847 label the \(c_2,\sigma c_2\) residues
are \(16850,27400\), both nonsquares, so the ratio has
trivial character; the saturated column now disappears.
At all other odd primes away from its one permitted
support the probe is still a unit. Global Hilbert
reciprocity therefore forces a **different** marked odd
prime. The probe has relative norm 1 to the quadratic
subfield, so the factors from conductors not divisible
by 63 still contribute no signed column.

The escape also persists for infinitely many exponents
\(b\) in the first seed's recurrence family: include
the strict band-1 phase at \(q\) in addition to the
binary and 36847 phases when returning along the
congruence progression. This does **not** prove that
the new prime splits in the oriented step or that its
rational local class is nonsquare. It gives an explicit
example of the extra freedom available when one can
guarantee neutrality at added odd support, rather than
merely rotating a 2-unit probe.
