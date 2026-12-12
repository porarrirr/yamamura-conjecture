# A cyclic half-turn probe recovers residue-degree-two nonsquares

[#1 scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7657916916).
Exploration, extending [#839](https://github.com/porarrirr/yamamura-conjecture/pull/839)
by using the full cyclic two-primary quotient instead of only its
quadratic subfield. It keeps a rational nonsquare unit at residue
degree two that both quadratic probes must miss. It does not
prove a pointwise seed for arbitrary degrees.

## Rational probe on a cyclic 2-primary quotient

Let \(n=q^{2r}\) be strict Q3, \(q\) odd prime, with actual \(A=L_nF_n\).
Take any nontrivial subfield \(F\subseteq \mathbf Q(\zeta_q)\) of
degree \(m=2^v\), generated cyclically over \(\mathbf Q\) by
\(\tau\) on its embeddings. One can take the maximal such \(m\).
Let \(t^2=d=(-1)^{(q-1)/2}q\) in the quadratic subfield of \(F\),
so \(\tau(t)=-t\). Write \(\iota=\tau^{m/2}\) and
\[
 C=\prod_{j=1}^{2r}N_{\mathbf Q(\zeta_{q^j})/F}(A(\zeta_{q^j})),\quad
 D=N_{F/\mathbf Q}(C),\quad
 R_F=t\prod_{i=0}^{m/2-1}
           \bigl(\tau^i C-\tau^{i+m/2}C\bigr).
\]
Independent conjugation of packet norms before taking their product
is allowed and does not change \(D\). Under \(\tau\) the product
cycles with one reversal, so \(R_F\) is rational. If it is zero, then
\(C\) is fixed by \(\iota\), and \(D\) is a rational square. In that
degenerate case define every probe bit to be zero. Otherwise
\(\Xi_p=(D,R_F)_p\). For \(m=2\), \(R_F\) is the negative of the
probe of #839; in particular they agree where \(v_p(D)\) is even.

As in [Cullinan–Gajek-Leonard](https://math.colgate.edu/~integers/z39/z39.pdf)
and #839, \(D>0\) and has the rational discriminant squareclass,
and strict Q3 makes it square at \(2\). At \(q\) the normalized
weight \(q^{2r}F_n(z)\) is \(1\bmod\mathfrak q\) at each order,
hence its total local norm is \(1\bmod q\); undoing the rational
normalization contributes only a square. Thus \(D\) is also
square at \(q\). Hilbert reciprocity gives
\[
                   \prod_{p\ne2,q,\ p\ {\rm finite}}\Xi_p=+1 .
\]
Every locally square prime is invisible. Neither the product law
nor this vanishing needs a collision-support estimate.

### Which nonsplit primes can contribute

At an odd unramified prime let \(f=\operatorname{ord}(\operatorname{Frob}_p
\mid F)\). For even \(f\), the Galois involution \(\iota\) is
Frobenius to the power \(f/2\); it pairs points inside each
Frobenius orbit. Write \(e_i\) for the valuation of \(C\) in an
orbit and \(r_i\) for the valuation of \(C-\iota C\) there. These valuations are independent of the representative; the
angular residues themselves can be different. Exactly \(f/2\) oriented pairs
occur per orbit in the product, up to changes of sign, so
\[
     v_p(D)=f\sum_i e_i,\qquad
     v_p(R_F)=\frac f2\sum_i r_i .
\]
If \(u=\chi_p(D/p^{v_p(D)})\) denotes the angular quadratic bit,
the tame Hilbert formula gives the bit
\(\frac f2 u\sum_i r_i\). Consequently all residue degrees
divisible by four are invisible, and the **only nonsplit sector
that can contribute is \(f=2\)**. In that sector
\(r_i=e_i\) when the normalized angular member of the orbit is
not Frobenius-fixed. If it is fixed, an extra valuation of the
difference can occur and is not thrown away. This is the
actual valuation of the anti-trace, not a trace of one residue.

The previous quadratic probe at a prime of order two in a cyclic
quartic field sees a **split** prime, with two even branch
valuations, so both of its individual symbols vanish. The
half-turn is the nontrivial automorphism over that quadratic
field, and the new \(f=2\) formula is not the quadratic probe
inflated to four labels.

For \(m>2\) the support need **not** be restricted to stationary
primes by the argument in #839. At a stationary-free place a
single pair with equal residues can give positive valuation of
\(R_F\), while the other pairs need not have square product.
The present proof uses only invisibility of the rationally
square places; it does not assume that every negative symbol
is an odd rational valuation or even a stationary contact.

## Exact \(f=2\) seed at \(n=5^{378}\)

For \(F=\mathbf Q(\zeta_5)\) and \(\tau(z)=z^2\),
\[
   R_F=\sqrt5\,(C-\tau^2 C)(\tau C-\tau^3 C).
\]
At \(p=19\) the residue degree in \(F\) is two and the sole
stationary contact factor is
\(g=X^2+15X+1\). The strict-Q3 degree is \(5^{378}\); its base-19
normalization exponent is 206 and its second-digit truncation
is 116. Work in \(\mathbf F_{19}[z]/(z^2-4z+1)\) with \(z\)
of order five. The actual divided digit at the contact is
\(17+12z\), so this one orbit is depth one. The two degree-two
orbit representatives, after dividing by \(19\) in the first
orbit and without dividing in the second, are exactly
\[
      c_0=13+10z,\qquad c_1=9z .
\]
Their norms give normalized rational unit \(12\bmod19\), a
nonresidue, and the full rational valuation of the normalized
critical product is \(2\). Here
\(c_0-\bar c_0=z-2\), \(c_1-\bar c_1=2-z\), and
\(\sqrt5=1+2(z+z^{-1})=9\) in the residue field. Hence
\(v_{19}(R_F)=1\), its divided residue is 11, and
\(\Xi_{19}=-1\). Changing the common clearing factor does not
affect this computation: the relative packet weights taken
together are scaled by its \((n-1)/4\)-th power, an even
exponent, so both resultant and probe squareclasses stay fixed.
The two quadratic symbols of #839 at this same prime are
trivial regardless of swapping, because 19 splits in the
quadratic subfield but the residue degree in \(F\) is even.
Thus this is a real additional local channel for the actual
harmonic polynomial, not a synthetic pattern.

Reciprocity therefore forces a **different rational nonsquare
place at this same degree** with residue degree 1 or 2 in \(F\),
in particular \(p\equiv\pm1\bmod5\). It may have even valuation
and is not identified by this argument. Neither of the old
quadratic probes can use this \(p=19\) seed as their residual.
The same place in the control degrees \(5^{142}\) and \(5^{164}\)
has the same contact factor and degree-two residue situation,
and depth one, but square rational units \(16,11\bmod19\);
both probes are positive there. The construction does not
impose the sign merely by contact shape.

### The residue-degree-two seed persists on an infinite actual tower

Keep \(p=19\), and put
\[
   B=19\operatorname{lcm}_{1\le j\le5}(19^j-1),\quad
   J=\operatorname{ord}_{B/5}(5),\quad T_0=360J.
\]
In the replay \(J=81900\) and \(T_0=29484000\). The polynomial \(H_6/X\) has degree five and nonzero constant
term. Hence the order of \(X\) in its finite quotient ring
divides \(B\): the semisimple residue factors have degrees at
most five and a single 19th power kills their nilpotent ideals.
The missing factor \(X\) just evaluates positive powers to zero.
Also \(v_5(B)=1\), since the only positive even \(j\le5\) are
2 and 4, and neither adds a factor of 5 to \(19^2-1=360\).
Thus \(5^a\bmod B\) is periodic once \(a\ge1\), and
\(X^{5^{j-1}}\bmod H_6\) is periodic in \(j\ge2\) with period \(J\).
The leading-coefficient and sign corrections in the regular
resultant depend only on the exponent modulo \(18\) and 2;
these are periodic along the same tail because \(18\mid B/5\)
and the exponent is odd. Each branch's tail product over one
period is a unit of \(\mathbf F_{19^2}\), so 360 complete cycles
give unit one. Therefore along \(a=378+T_0k\), once the leading
two digits and \(e\bmod2\) are retained, the contact factor and
the whole pair of regular orbit products are exactly those at
the anchor. The divided digit stays unchanged, since the
retained terms are indexed by multiples of \(19^{e-1}\)
and at a fifth root their powers depend only on \(e\bmod2\).

There are arbitrarily large such \(k\) also in strict Q3:
the simultaneous rotation by
\((T_0\log_2 5,T_0\log_{19^2}5)\) returns to the anchor's open
neighborhood in the two-torus. This keeps the dyadic quartile,
the parity of \(e\), and
\(\lfloor 5^a/19^{e-1}\rfloor=116\), all interior at the anchor.
The recurrence holds in the compact closure of the orbit and
uses no logarithmic independence claim. On this infinite
subsequence the actual quartic probe is negative at \(19\),
both quadratic probes are trivial there, and a separate rational
nonsquare place in the specified residue sectors is forced at
each degree. This is still a variable-degree family, not a
statement for every prescribed degree.

## Exact computation and audit boundary

The stationary screen is the gcd of the leading harmonic
polynomial \(H_b\) with \(X^n-1\), using modular powering;
normalization replaces \(H_b(X)\) by \(H_b(X^{p^e})\), which
has the same geometric zero set. To compute the regular
orbit product at \(z\) or \(z^2\), for each \(j\) use
\(X^{5^{j-1}}-z\) or \(X^{5^{j-1}}-z^2\) and cut out the
actual contact. The quotient modulo \(H_b\) is obtained by
first reducing the numerator modulo \(H_b\) times the cut.
The residual resultant is then an exact Euclidean resultant
over \(\mathbf F_{19^2}\), including the leading-coefficient
and resultant sign powers for the removed high degrees.
Apply Frobenius \(p^e\) to this regular product and multiply
by the separately lifted divided digit. A second rational
resultant with the full contact factor removed checks the same
normalized determinant unit independently of the quartic orbit labels. None of the individual
exponents requires materializing \(5^{378}\) roots.

Replay `python3 Yamamura/Research/check_cyclic_halfturn_antitrace.py`
with Python-FLINT, and `python3 scripts/verify.py`. Lean checks
rotation signs, even-depth invisibility and finite residue
certificates; the number-field and Hilbert product arguments
are written mathematics. The remaining pointwise obstacle is
a nonzero residual for every prescribed degree, or a mechanism
excluding simultaneous square at all actual colliders with
both old signs. No target, result, graph or workflow change.
