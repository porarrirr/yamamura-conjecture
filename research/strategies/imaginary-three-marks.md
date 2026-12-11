# The ramified sign and three content marks at imaginary quadratic Q3 degrees

Refs #1, #539, #623, #645, #659 and #660. This is an arithmetic
necessity on the actual projected content, not an assertion that
a p-adic witness is already selected.

Let q≡7 mod8 be prime and let n=q^(2a), a≥1, be in strict dyadic Q3.
Take A=L_n F_n and E=Q(sqrt(-q)). Let

    T = Π_{j=1}^{2a} N_{Q(ζ_(q^j))/E}( A(ζ_(q^j)) ),
    g = content(T)>0 on the basis 1,(1+sqrt(-q))/2.

Then N_E(T) is the actual cyclotomic product. By the primitive
quadratic descent of #659, a square discriminant implies

    T = σ g β²,   σ∈{+1,−1},   β∈O_E.

The same σ is used at all local places. The actual 2-adic word
from #659 is w=3 for q≡23 mod24 and w=7 for q≡7 mod24,
in both embeddings. In particular the sign-detecting residue
w mod4 is 3 even in the q≡7 mod24 sector where the old
(2/g) mark is silent.

## Ramified sign at q and independent mark in the formerly silent sector

At the totally ramified prime q, reduce q^(2a) F_n at
ζ_(q^j)→1. Every term except the term in degree n vanishes,
and that term reduces to 1. Thus T modulo the ramified prime
of E is (L_n/q^(2a))^((n−1)/2), a nonzero square in F_q;
in particular q∤g. Since q≡3 mod4, (g/q)=σ. At 2 the same
sign gives g≡3 mod4 if σ=+1, and g≡1 mod4 if σ=−1.
The quadratic reciprocity sign therefore gives

    (q/g) = (g/q) (−1/g) = −1.                         (1)

Symbols with composite positive denominator are Jacobi
symbols. This forces at least one p|g with **odd** v_p(g)
and (q/p)=−1. It applies to *every* q≡7 mod8 in the pure
prime-power Q3 family, not just q≡23 mod24 and not just a
fixed set of q. For q≡7 mod24 the old dyadic constraint
alone gave g≡1 or 7 mod8 and no negative character of 2.
Here the marked prime is inert in the **real** quadratic
field Q(sqrt(q)); it can be split or inert in E.

## The exact 3-adic word and simultaneous marks

Let e=floor(log₃ n), b=floor(n/3^e)∈{1,2}. In
characteristic 3, 3^eF_n(ζ) reduces to x if b=1 and
x(1−x) if b=2, with x=ζ^(3^e). The norm of x to E is
1 since the sum of the subgroup exponents vanishes.
The exact cyclotomic identity

    N_{Q(ζ_(q^j))/Q(ζ_q)}(1−ζ_(q^j)) = 1−ζ_q

follows by evaluating X^(q^(j−1))−ζ_q at X=1.
Write u=N_{Q(ζ_q)/E}(1−ζ_q). Inversion gives
conjugate(u)=−u, since (q−1)/2 is odd and the product of
the contributing roots is 1; N_E(u)=Φ_q(1)=q. Hence
u²=−q. The twist by 3^e changes u by at most a sign,
the same at each level, so the even product is not affected.
The clearing factor (L_n/3^e)^((n−1)/2) equals 1 mod3.
Consequently T reduces exactly to 1 in band 1 and
(−q)^a in band 2, at every place above 3.

When q≡23 mod24, 3 splits in E and both residues are 1
in F₃. A hypothetical square forces g≡σ mod3.
Combining with the old word w=3 at 2 gives the sharper
signed CRT condition

    σ=+1  ⇒  g≡19 mod24;       σ=−1  ⇒  g≡5 mod24.

In particular the three actual characters satisfy

    (2/g) = (3/g) = (q/g) = −1.

They constrain the parity vector of the actual prime
support of g. They do NOT imply a single prime is negative
for all three. If the squarefree part of g consists of only
one prime p, its residue must be 19 mod24 if p splits in E
and 5 mod24 if p is inert in E: indeed σ=(g/q)=(-q/p).
At n=q², if such a p supports the upper conductor and has
order 1 or 2 modulo q, the no-jump lemma (#660) forces
p≡1 or −1 mod q², respectively. As n≡1 mod24, the split
order-1 case gives p≥18n+1, and the inert order-2 case
p≥6n−1. These last bounds are **only** for the stated
singleton upper profiles; a lower-only or several-prime
content is not covered by the bound.

## Detecting actual content rather than just resultant support

At a tame p≤n, let b=floor(n/p^e) for highest p^e≤n.
The singular roots are exactly the nonidentity n-th roots
of unity in the reduction of Σ_{j=1}^b X^j/j, by the
leading-digit normalization and Frobenius. If there is
only one singular root over the algebraic closure, it is
linear, p≡1 modq, and lies over exactly one of the two
places of E. Thus p does not divide g, even if its one
actual depth exceeds one. If there are no singular roots
then of course p∤g. This gives the uniform exclusion
b≤2 (for pure powers), not merely p-adic nonvanishing of
an individual factor.

In band 3 (thus p≥5), p|g needs both distinct nonzero
roots of X²/3+X/2+1, whose product is 3. If they form a
quadratic orbit, then raising to p on the odd prime-power
torsion acts as inversion, so their product would be 1.
Thus both roots must be linear; at n=q² and p≤n, they
then have order q and p divides Φ_q(3). This condition
is necessary, not sufficient: the two split labels must
also differ. A repeated root contributes only one place,
as the torsion polynomial itself is separable.

Exact below-degree checks at n=7²,79²,167²,239² give
respectively no singular primes, the sole p=317, no
singular primes, and p=479,5737. In each nonempty case
the complete singular gcd has precisely one nontrivial
linear root. The 2 and q primes are units as above.
Hence **all primes dividing the actual projected content
g exceed n in all four examples**, whether or not the
discriminant is square. Under the square hypothesis
(1) now requires an above-degree real-quadratic negative
prime even for 7² and 79². All four degrees are previously
covered; this is an exact localization of an obstruction,
not a new frontier and not an identification of its prime.

## Replay and next obligation

    python3 Yamamura/Research/check_imaginary_three_marks.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The Python replay directly multiplies cyclotomic conjugates
modulo 3 with compatible embeddings, checks the character
implications, and enumerates the complete singular gcds
below the four prescribed degrees, removing X=1 explicitly.
Lean checks the reciprocal product algebra, scalar power
and ramified square, sign and CRT, and the arithmetic
singleton bounds. The local-field and ideal-sign linkage
uses the written proofs and #659, not a Lean endpoint.

First unresolved obligation: forbid actual projected
content in the required signed sectors (particularly the
split and inert no-jump above-degree branches), or find a
surviving odd valuation or nonsquare unit at every
prescribed prime square. An odd projected depth at an
inert prime still has even rational valuation; it alone
does not prove the conjecture.
