# Exact discriminant units at below-degree primes from short harmonic rows

Follow-up to [the Band-2 zero lift](band2-zero-fresh-digit.md),
#203 and the general wild transfer #705.
This is a uniform exact evaluation of a **given**
odd prime \(p\le n\) for an odd-square degree, not
a uniform selection of such a prime. It avoids a
degree-\(n\) polynomial or factoring the discriminant.

Let \(n=p^v m\) with \(p\nmid m\), and put
\(a=\lfloor\log_p n\rfloor\), \(b=\lfloor n/p^a\rfloor<p\).
Let \(H=H_b=X+X^2/2+\cdots+X^b/b\) over \(\mathbf F_p\).
The nonidentity contact factors are precisely the
factors of
\[
     G=\gcd(H,(X^m-1)/(X-1)).
\]
The latter norm polynomial is squarefree because
\(p\nmid m\). The Frobenius appearing in the reduction
of \(p^a F_n\) permutes its roots, and does not change
this set. Thus \(G\) is squarefree even when \(H\) has a
multiple root. If \(v>0\) and \(H(1)=0\), include a
separate identity lift, but omit its tame level.

## 1. The regular factor needs only short moduli

Write \(R=(X^m-1)/((X-1)G)\), and
\(h=\operatorname{lc}(H)\).
To compute \(R\bmod H\), take
\(X^m-1\bmod H(X-1)G\) by binary powering, then
divide its remainder by \((X-1)G\) exactly.
The regular product is
\[
 C=(-1)^{\deg(R)\deg(H)}
     h^{\deg(R)}
     \operatorname{Res}(H/h, R\bmod H).
\]
The monicity of \(H/h\) is essential here. If one
keeps \(H\) rather than \(H/h\), reducing the degree
of the *second* resultant input loses a power
of \(h\). The exact unit of the original full
critical resultant includes the displayed factor.
It is not safe to drop it even when some earlier
examples happen to keep their square character.
This also explains the explicit normalization
correction in #797.

At all finite unramified regular factors the
product over \(\mathbf F_p\) is \(C\). If
\(p\mid n\), repeating the tame residues through
the wild copies raises this product to \(p^v\),
which leaves it unchanged in \(\mathbf F_p\).
The nonsingular identity residue, if present,
contributes \(H(1)^{p^v-1}=1\).

### Closed saturated-row check

When \(Q=bH/X\) is squarefree, has \(Q(1)\ne0\),
and all its roots are critical so that \(G=Q\),
put \(r=b-1\). The regular product simplifies to
\[
 C=(-1)^{r(r-1)/2}
       \frac{m^r}{b^{m-b+2}Q(1)\operatorname{Disc}(Q)} .
\]
Indeed for every root \(\alpha\) of \(Q\),
\(R(\alpha)=S_m'(\alpha)/Q'(\alpha)\) with
\(S_m'(\alpha)=m\alpha^{-1}/(\alpha-1)\).
Multiply those values, use the product formulas
for the roots and the derivative, and multiply
the remaining powers of \(X/b\) in \(H\).
The factor \((-1)^{(m-b)b}\) cancels since
\(m\) is odd. This independently reproduces
the Band-2 regular unit at a zero and gives
an explicit check at saturated Band 3.

## 2. Exact nonlinear Teichmüller digits without large polynomials

For a degree-\(f\) irreducible factor \(g\) of \(G\)
use the unramified polynomial ring of degree \(f\)
obtained from any monic integral lift.
At precision \(p^k\), raise its root representative
to \(p^L\), with \(f\mid L\) and \(L\ge k-1\),
to obtain the Teichmüller lift \(z\): the
principal unit is killed and the residue is
fixed. The same method works at the identity.

In level \(j\) of the harmonic coefficients,
set \(x=z^{p^{a-j}}\). A row term indexed by
\(s+pt\) uses weight \(x^s(x^p)^t\).
The geometric moment interpolation from the
Band-2 note works with base \(x^p\) in the
unramified ring, even though \(x^p\ne x\).
There are only two block lengths per row.
Increasing precision determines the normalized
depth \(d\) of \(p^aF_n(z)\) by the minimum
valuation of its coordinates in the unramified
power basis. The value is nonzero in characteristic
zero by irreducibility and the smaller cyclotomic
degree, so this procedure terminates. The
residue norm \(u\) of its divided coordinate
is computed by raising to
\((p^f-1)/(p-1)\) in the residue field.
For example in a quadratic root field with
monic polynomial \(X^2+B X+C_0\) it is simply
\(u_0^2-Bu_0u_1+C_0u_1^2\), which supplies
an independent comparison.

For \(v=0\) the exact rational discriminant
valuation is \(-a(n-1)+\sum f d\)
over the nonidentity contact factors, and its
unit is \(nC\prod u\). For \(v>0\), start
from \(v-a(n-1)\) and add the tame \(fd\) for
each nonidentity factor. For each wild layer
apply #705: \(W_k=a+v-2k+2-[z=1]\),
\(e_k=p^{k-1}(p-1)\). If \(d\le W_k\) its
contribution is \(f e_kd\); otherwise it is
\(f(e_k W_k+p^{k-1}r)\). The angular order
\(r\) is 1 at identity or when the full finite
log is nonzero, 2 at a nonlinear root where
that log vanishes, and 3 at a nonidentity
prime-field root where it vanishes.
All singular wild-layer units reduce to 1,
as in the general #705 norm rule. Hence the
full unit here is \(m C\prod u\), where
identity adds no tame unit factor.
The resulting odd valuation or nonsquare
unit certifies rational nonsquareness.

### Uniform sparse-parent consequence at prime squares

For \(n=q^2\), \(p\le n\), \(p\ne q\), we always
have \(b<q\): if \(p<q\) use \(b<p\), and if
\(p>q\) use \(p^a>q\).
With \(f=\operatorname{ord}_q(p)\), every contact
orbit in either conductor has degree at least
\(f\), yet the total number of nonzero contact
roots is at most \(b-1\).
Thus \(b-1<2f\) leaves at most one orbit across
**both** layers, with no same-prime cross or
within-layer cancellation. This applies at every
below-degree prime in the maximal odd
\(f=(q-1)/2\) sector, without a fixed band cap.
There every odd depth survives rationally;
under local squareness the sole potential
positive depth is even and both tame Hasse
signs are +. It complements the above-degree
cut #798; neither assertion controls all the
relatively split high primes or smaller
Frobenius orders.

## Actual irreducible Band-3 unit witness

For \(n=56871^2=3234310641\), \(p=179\),
the leading band is 3 with exponent four.
The two nonzero roots of \(H_3\) are one
irreducible quadratic of order 801, fully
stationary. Their common depth is one,
so their total rational valuation is **even**.
The two exact normalized residue coordinates
are \((48,112)\) in the quadratic power basis;
their norm is 10. Using the saturated regular
product above, the full normalized unit is
38 modulo 179, a nonresidue. Thus this is a
complete local nonsquare certificate, not
an odd-depth count or an angular criterion.
No claim is made that this is the first
coverage of that degree.

## Stability after making the same prime a degree prime

Suppose \(H_b(1)\ne0\) and every contact depth
at the seed degree is strictly below \(a\).
Multiplying \(n\) by \(p^{2h}\) fixes the leading
band and prime-to-\(p\) part \(m\).
At precision through the respective divided
digits the coefficient row bounds are unchanged;
the Teichmüller power is merely conjugated
by \(p^{2h}\), and the initial constant was
already invisible at this precision.
Thus depths and divided residue norms are the
same. In the wild valuation formula the thresholds
counted from the top begin at \(a-v+2\) and step
by two, independent of \(h\). A depth \(<a\)
cannot encounter additional deep layers when
new lower layers are added. This preserves
both the rational valuation parity and residue
unit. The nonzero identity assumption ensures
there is no newly introduced singular identity
factor.

In particular the irreducible Band-3 witness
at \(56871^2,p=179\) forces rational nonsquareness
on infinitely many strict-Q3 descendants
\(56871^2\cdot179^{2h}\). The angular-silent
actual witness \(21883475^2,p=461\) retains its
odd rational valuation on all descendants
by 461; the tame residual root and its square
ordinary markers are unchanged. Conversely
the known locally square cancellation at
\(1315485^2,p=811\) stays locally square
when multiplied by \(811^{2h}\). These directions
show that tower stability concerns the exact
local class, not automatic nonsquareness.
Irrationality of \(\log_2(p^2)\) supplies the
infinitely many strict-Q3 returns.

## Verification

Replay `python3 Yamamura/Research/check_short_band_units.py`
with Python 3.12.16/python-flint 0.9.0.
There are 114 exact comparisons to the full
integer harmonic resultant, including 11
degree-dividing primes and one identity contact.
90 independent dense nonlinear root
evaluations check the geometric moments at
quadratic through quartic extensions.
There are independent exact controls for
the Band-2 zeros, all four prior #797 actual
short-band ledgers, and this actual irreducible
Band-3 unit (direct filtered sums and quadratic
norm, plus the closed regular expression).
The number-field and #705 transfers are
written mathematics; the finite-moment and
quadratic norm algebra are Lean checked.
The three exact degree-prime towers are replayed
through 16 descendants each.
