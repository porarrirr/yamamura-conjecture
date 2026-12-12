# Cut for the odd-depth inversion block in the Hasse signs

Scope: [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7659580853), following
[#844](https://github.com/porarrirr/yamamura-conjecture/pull/844),
[#846](https://github.com/porarrirr/yamamura-conjecture/pull/846) and
[#847](https://github.com/porarrirr/yamamura-conjecture/pull/847).
The requirement is simultaneous local squareclasses and the products
\((-1,+1)\), not merely the existence of another noncollision witness.
The result here removes an entire part of the contact support from
the geometric prefactor of the second Hasse sign, and gives a
uniform necessary condition for the sign pair in a sector of prime-square degrees.

## Exact local cut

Let \(n\) be an odd square and \(p\nmid 2n\) a tame prime. Normalize the
harmonic weight to an integral \(p\)-adic polynomial. Let \(g\) be the
monic product of the geometric factors of \((X^n-1)/(X-1)\) at which the
weight has **odd** positive depth. This is Frobenius stable; it is not
necessarily stable under inversion. Let \(g^*\) be its monic reciprocal,
\(H=\gcd(g,g^*)\), \(C=g/H\), and put \(t=\deg C\) and \(2h=\deg H\).
The roots of \(H\) form all the complete inverse pairs in \(g\);
\(C\) has no pair. The cut is on *odd depths*, not on the set of
all colliding roots.

Write the roots of \(H\) as pairs \(z,z^{-1}\) and let \(T\) be the
monic polynomial of the pair traces \(z+z^{-1}\). Trace values are
distinct since a trace determines its unordered pair. Pairing the
four differences between two pairs gives the square of the
difference between their traces. Within one pair the squared
difference is \((z+z^{-1})^2-4\). Hence
\[
 \operatorname{disc}H=T(2)T(-2)\operatorname{disc}(T)^2
   =(-1)^h H(1)H(-1)\operatorname{disc}(T)^2.
\]
Moreover \(H(-1)\) is a nonzero square in \(\mathbb F_p\) **before**
taking its character. Indeed each odd-order root \(z\) has a
unique square root \(u\) in \(\mu_n\), commuting with both Frobenius
and inversion. Then \((1+z)(1+z^{-1})=(u+u^{-1})^2\).
The product of \(u+u^{-1}\) over the inverse pairs lies in
\(\mathbb F_p^\times\), since Frobenius permutes those pair values.
This reasoning does not require every pair itself to split.

Use \(\chi\) for the quadratic character. Let \(a\) be the angular
unit of the full norm and \(b\) the product of the angular norm
units of the odd-depth factors, as in the tame calculation in
#846. Its untwisted local Hasse sign is
\[
 \epsilon_p(U)=
 \chi\!\left((-1)^{r(r-1)/2}a^{r}b\,\operatorname{disc}(g)\right),
 \qquad r=\deg g.
\]
The ratio \(\epsilon_p(V)/\epsilon_p(U)=\chi(g(1))\).
The discriminant of \(g=HC\) has the cross resultant only as a square.
Since \(r=2h+t\), the binomial parity contributes the additional
\((-1)^h\); also \(a^{2h}\) is square. Thus the exact twisted sign is
\[
 \boxed{\epsilon_p(V)=
   \chi\!\left((-1)^{t(t-1)/2}a^t b\,\operatorname{disc}(C)C(1)\right).}
\]
The angular unit \(b\) still uses **all** odd-depth factors. If the
local determinant is square, \(\chi(a)=1\) and its remaining
contribution disappears. If \(C=1\), the twisted sign is
\(\chi(b)\) irrespective of the norm squareclass. Neither statement
asserts that \(b\) is square. For a sharp local algebra control,
over \(\mathbb Q_3\) at \(n=49\) choose weights with depths \(1,2\)
on the unramified factors of degrees \(6,42\) and with nonsquare
angular norms on both (finite-field norms are surjective).
The total valuation \(6+84\) is even, the full angular unit is
square, and \(C=1\), but the twisted sign is negative. The
ratio is neutral, so both signs are negative. This is not an
actual harmonic example.

## Uniform neutral sector for the sign ratio

Suppose \(p^k\equiv-1\bmod n\) for some odd \(k\).
For each nonidentity root of order \(d\mid n\), its orbit degree is
\(2m\), where \(m\mid k\) is odd, and \(p^m\) is inversion in
this orbit. Its contribution to \(g(1)\) has character
\[
 \chi\bigl(N_{\mathbb F_{p^{2m}}/\mathbb F_p}(1-z)\bigr)
 = (1-z)^{(p^{2m}-1)/2}
 = (-z^{-1})^{(p^m+1)/2}
 = -\chi(-1).
\]
In the last step the odd order of \(z\) divides
\((p^m+1)/2\), and \(m\) is odd. In particular, for \(p\equiv3\bmod4\)
the ratio is \(+1\), for **every** assignment of depths constant on
Frobenius orbits. For \(p\equiv1\bmod4\) the ratio is instead
\((-1)^{\#\text{ odd-depth orbits}}\).

For an even-order orbit of size (2m) with halfway inversion,
the same formula before imposing oddness is
(-chi(-1)^m). Thus the condition on the order can be stated
for arbitrary prime squares as (v_2(operatorname{ord}_q(p))=1).
In a complementary sector, if (pequiv1mod4) and
(operatorname{ord}_n(p)) is odd, all Frobenius factors of (H)
have odd degree. The Frobenius permutation on its roots is
even, so its discriminant and (H(1)) are squares. In that
sector the entire ratio is (chi(C(1))).

This applies uniformly to \(n=q^2\) when \(q\equiv3\bmod4\),
\(p\equiv3\bmod4\), and \(\operatorname{ord}_{q}(p)\) is even.
The order modulo \(q^2\) is the order modulo \(q\) or \(q\) times
that order, hence is \(2\bmod4\). Its halfway power is the unique
nonidentity element of order two, namely \(-1\).
Consequently, **if all ramified collision ratios are \(+1\)**,
a degree with the desired pair \((-1,+1)\) must have a tame
collision with ratio \(-1\) outside this neutral sector.
This is a restriction on where the two signs can separate, not
an exclusion of the simultaneous configuration. We do not
assume ramified positivity for arbitrary degrees. Oddness of
the inverter power cannot be dropped: a primitive factor of
\(X^{25}-1\) over \(\mathbb F_3\) has ratio \(-1\).

## Orientation-free quartic certificate at \(p\equiv1\bmod4\)

The residual can be computed in the trace coordinate without
choosing an oriented lift \(z\) over its trace. Let \(R(Y)\)
have one root \(z+z^{-1}\) for each root \(z\) of \(C\), so
\(R\) is squarefree and \(\deg R=t\). For two roots of \(C\),
\[
  (z+z^{-1})-(w+w^{-1})=(z-w)(1-(zw)^{-1}).
\]
The product of the unit factors \(1-(zw)^{-1}\) over all
unordered pairs is Frobenius invariant and nonzero, since
\(C\) has no inverse pair. Thus \(\operatorname{disc}R\) and
\(\operatorname{disc}C\) have the same squareclass, with an
explicit square quotient. Also,
\[
 C(1)^2=(-1)^tR(2)\prod_{C(z)=0} z.
\]
The root product lies in \(\mathbb F_p^\times\) and has odd
order. If \(p\equiv1\bmod4\), its order divides \((p-1)/4\);
therefore \(\chi(C(1))=\bigl((-1)^t R(2)\bigr)^{(p-1)/4}\).
This exponent is evaluated in \(\mathbb F_p\) and is always
\(\pm1\) for the trace polynomials here. In particular the
twisted sign is exactly
\[
 \epsilon_p(V)=
 \chi\bigl(a^t b\operatorname{disc}R\bigr)
       \bigl((-1)^tR(2)\bigr)^{(p-1)/4}.
\]
This still needs the angular units; it removes the orientation
choice, not the local-square requirement.

One can construct \(R\) using only polynomial arithmetic in
the trace coordinate and no factorization. The monic reciprocal
polynomial \(g g^*\) satisfies
\(g(X)g^*(X)=X^{\deg g}Q(X+X^{-1})\).
Recover \(Q\) by expanding symmetric powers with
\(D_0=2,D_1=Y,D_{j+1}=YD_j-D_{j-1}\), so
\(D_j(X+X^{-1})=X^j+X^{-j}\).
Its roots have multiplicity exactly two for the complete pairs
and exactly one for the asymmetric roots; hence
\(R=Q/\gcd(Q,Q')^2\) since the characteristic is odd.
The qualification \(p\equiv1\bmod4\) is essential for orientation
independence in this formula: over \(\mathbb F_7\) the roots 2
and 4 have odd order and the same trace, but \(1-2\) is a
nonsquare and \(1-4\) is a square.

## Checks and the residual obligation

The Python-FLINT replay checks 6,397 exact finite-field subsets
of cyclotomic factors (1,114 with both stable and asymmetric
roots), including 884 and 1,207 odd-inverter subsets in the
two residue classes of \(p\bmod4\). It independently computes
the actual shallow odd-depth factors at \(n=25,p=31\),
\(n=231^2,p=43\), and \(n=237^2,p=1423\), lifting each split
root modulo \(p^2\). In each case \(H=1\) and the two
asymmetric roots give ratio \(-1\). In particular the new
cut does not dispose of either of the fixed-bank matches from
#846. It shows that their sign separation comes from the
asymmetric residual, not an inversion-stable block.

Replay:
```sh
python3 Yamamura/Research/check_inversion_odd_depth_sign.py
```

The Lean file checks the underlying reciprocal and trace
product identities and the binomial parity identity, not the p-adic,
Frobenius, or local-global conclusions. Further work must
control the asymmetric odd-depth factors, the angular unit
\(b\), and the remaining possible collision primes in the
actual anchor degrees; none is assumed away by the cut.
