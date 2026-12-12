# Witt carry, angular values and a two-sign exclusion on a full-band class

[Scope #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7655330975).
The two-scalar angular formula of [#819](https://github.com/porarrirr/yamamura-conjecture/pull/819)
extends from rational roots to **every finite residue extension**.
At second digit zero, on a two-pair odd-degree \(S_3\) class,
it gives a local obstruction to the unequal Hasse signs
even at primes \(p\equiv3\bmod4\). This uses the original
harmonic polynomial and does not assert that all
cancellation sites satisfy the class hypotheses.

## Carry vanishes at a finite-log contact

Let \(K/\mathbb Q_p\) be unramified with residue field \(k\),
write \([x]\) for the Teichmüller lift, and \(\sigma\) for
Frobenius. For \(x\ne0,1\) with \(\Lambda(x)=0\), put
\[
 \mathcal B(Z)=\big(1-Z^p-(1-Z)^p\big)/p,\quad
 B(x)=\mathcal B([x])/p\bmod p,\quad
 D(x)=\sum_{j=1}^{p-1}x^j/j^2.
\]
The key extra fact is
\[
                         [1-x]\equiv1-[x]\pmod{p^2}.       \tag{1}
\]
Indeed \(\Lambda(x)=0\) gives
\((1-[x])^p\equiv1-[x]^p\pmod{p^2}\).
Every lift of \(1-x\) has the same \(p\)-th power modulo \(p^2\)
as \([1-x]\). Applying \(\sigma^{-1}\) proves (1).
This is why replacing a Teichmüller representative by its
complement is safe here even when \(\Lambda'(x)\ne0\).

The formula for \(\mathcal B\) and its binomial complement
and inversion identities now give
\[
 B(1-x)=B(x),\qquad B(1/x)=-x^{-p}B(x).
\]
The finite dilogarithm identities used in #819 were
polynomial identities, so in \(k\) they give
\[
 D(1-x)=-\frac{x^p}{(1-x)^p} D(x),\qquad
 D(1/x)=x^{-p}D(x)
\]
at the same contact, without replacing \(x^p\) by \(x\).

## Exact angular value, including the second digit

Let \(P=p^\nu\), \(\nu\ge2\), and suppose the leading band
is \(p-1\) with second digit \(t=\lfloor n/(P/p)\rfloor\bmod p\).
Use \(x\) for the residue of \(\alpha^{P}\), where \(\alpha\)
is the original Teichmüller torsion root. Put \(y=x^{1/p}\)
(the inverse Frobenius in \(k\)). The normalized divided
first value is
\[
 u_t(x)=B(x)-D(1-x)+ x^{p-1}\sum_{j=1}^{t}y^j/j .           \tag{2}
\]
Indeed the top \(P\)-multiples contribute the ordinary
finite log lifted to mod \(p^2\) at \([x]\), which equals
\(\mathcal B([x])-pD(1-x)\bmod p^2\).
Every full \(p\)-block of the next level vanishes by
\(\Lambda(y)=0\). The terminal block starts at
\((p-1)p\) in the \(P/p\) indexing, with factor \(x^{p-1}\).
The constant vanishes at precision \(p^2\).
For rational \(x\), (2) recovers the simpler formula of
#819. The more general \(x^{p-1}\) factor and inverse
Frobenius on the short tail are essential.

Write \(X=x^p,\ Y=(1-x)^p=1-X,\ a=D(x)/Y,\ b=B(x)\).
For \(t=0\) the unscaled angles at
\(x,1-x,x^{-1},(1-x)^{-1}\) are
\[
                 b+Xa,\quad b-Ya,\quad
                 -(b+a)/X,\quad -(b-a)/Y .                 \tag{3}
\]
The data \(a,b\) are genuine invariants of a representative,
not adjustable. For general \(t\), each expression just
receives its separate known short-tail term from (2).

## Consequence for the two-sign obstruction

Suppose a joint \(S_3\)-Frobenius class of odd residue degree
has two active inverse pairs of odd torsion. Choose them as
\(x,1-x,x^{-1},(1-x)^{-1}\). In particular \(X,Y\) are both
nonzero odd-order elements and not \(1\), so the slopes
\(X,-Y,1,-1\) in (3) are all distinct:
\(X=-Y\) contradicts \(X+Y=1\), and neither can be
\(-1\). When \(t=0\) and \((a,b)\ne(0,0)\),
**at most one** angle vanishes. The other three orbits
have depth exactly one.

Assume that the full local determinant is square and
that this class has even total depth (for example it
is the only class with contacts at \(p\)). Then even
if the fourth orbit is deeper, its depth is odd.
Thus all four depths are odd. The product of the
four twist values is
\[
     (1-x)x(1-x^{-1})(1-(1-x)^{-1})=x(1-x),
\]
which has odd order and is a square. Taking the
residue norms does not change that conclusion.
At a locally square full determinant, multiplying by
the unit twist \(1-X\) changes the Hasse sign by the
product of its residue characters on the odd-depth
pieces (from the odd local Hilbert-symbol formula).
The four contributions of this class therefore give
ratio \(+1\), **also when \(p\equiv3\bmod4\)**.
In the isolated case the class cannot yield
\((-,+)\). If even total depth holds for each such
class at a site and no other classes contribute
a ratio, the same conclusion holds for the whole site.

The same formula applies at \(t=p-1\), because the full
short tail is \(\Lambda(y)=0\). In particular suppose all
active root orders divide \(q^2\) for an odd prime \(q\),
there is a mixed two-pair class as above, \(q\ne p\),
and all active residue degrees equal an odd \(f\). In the
range \(6f\le p-3<12f\) the full-band count of #819
allows only one joint class: each active odd-degree
class uses at least \(6f\) finite-log zeros. Under these
hypotheses the even-total assumption follows automatically
from local squareness, so the endpoint digits exclude
\((-,+)\) unless both scalars vanish. The equal-degree
hypothesis applies, for instance, when active orders
are \(q,q^2\) and \(p^{\operatorname{ord}_q(p)}\equiv1
\pmod{q^2}\).

For general \(t\), the four zero conditions become four
affine lines in the scalar pair \((a,b)\), with those same
four distinct slopes. An even-total class which gives an
unequal twist ratio must have an even-depth orbit in
each of the two orientations: the direct pair has
square twist, the inverse pair contributes \(-1\) only
to the extent of its odd depths. Thus two affine
vanishing lines, one direct and one inverse, must
intersect at the actual scalar pair. This leaves at
most four exact local candidates, not a recurrence
proving that they cannot occur. For \(t=0\) their
only intersection is the double zero of both scalars,
which is the genuinely higher-depth case.

For an even residue-degree inverse orbit let
\(\tau\) be half Frobenius and choose \(z^2=x^p\) in
the odd torsion group, so \(\tau z=z^{-1}\).
Then \(B/z\) is anti-invariant, \(D/z\) invariant, and
at \(t=0\) the trace of \(u_0/z\) to the fixed field
is \(-D/z\): the coefficient \(X/(1-X)\) and its
inverse conjugate sum to \(-1\). In particular if
\(D=0\ne B\), the angular norm is the norm of a
nonzero trace-zero element, with quadratic character
\(-\chi(-1)\) in that fixed field. This supplements,
but does not replace, the degree-two norm
projection of #677.

Replay `python3 Yamamura/Research/check_full_band_witt_angular.py`.
It checks the vanished carry, inversion/complement
formulas and direct normalized lifted values in actual
finite-log contact fields of degrees 1, 2, 3 and 8.
Lean checks the scalar-line separation and resulting
parity arithmetic; the field/Teichmüller formula
and the Hasse implications are written proofs.
Different \(S_3\) classes at one prime need not have
even depth separately; coupling them globally and
dealing with deeper vanishing remain open.

## An actual square angular class, and an additive lift consequence

At the strict-Q3 degree \(n=29^{33878}\), the actual
full-band prime \(p=59\) has second digit zero and the eight
active roots \(4,5,12,15,16,21,45,48\) form two two-pair
classes. The exact lifted angles in that order are
\(33,38,56,40,32,23,6,47\), all nonzero. The regular
unit is 57, and the full unit is 49: this actually
is a locally square site. Its two Hasse signs
are equal (in fact both positive: the eight odd
depths give the sign of \((-1)^{28}R\), with split
contact trace and square \(R\)). A separate true
witness is at \(p=11\), band 8, no contact and
normalized unit \(8\bmod11\) nonsquare. The code
checks this without forming the global resultant;
the very large moduli powers are reduced using the
verified finite cyclic period.

Equation (1) also sharpens any same-class **mixed**
test. If representatives \(x,1-x\) have orders \(q,q^2\),
then \((1-x)^q=x^j\) for some \(1\le j<q\); using
(1),
\[
                  (1-[x])^q-[x]^j\equiv0\bmod p^2 .
\]
It follows that \(p^{2f}\) divides
\(N_{\mathbb Q(\zeta_q)/\mathbb Q}((1-\zeta_q)^q-\zeta_q^j)\),
with \(f=\operatorname{ord}_q(p)\). This is a small
additive resultant on the *lower* field; it does
not need the large upper harmonic norm. It is nonzero:
over characteristic zero, exact equality would give
\(|1-\zeta_q|=1\), forcing a primitive sixth root, not
odd prime order. For this proof the two representatives
can be chosen after inversion; the resulting \(j\)
can change, but the divisibility still holds.

For instance, if \(q\) is safe with \(q\equiv3\bmod4\)
and \(f=(q-1)/2>1\), such a full-band mixed class is
impossible. The residue norm of the upper odd-order
root \(1-x\) to \(\mathbb F_p\) must be 1, since
\(q\nmid p-1\). But the lifted half norm of \(1-[x]\)
is a sign of \(\sqrt{-q}\); squaring gives \(-q\)
directly by the product over both halves and odd
half-size. The corresponding mod-\(p^2\) norm is 1
by (1), so \(p^2\mid q+1\), whereas the \(6f\le p-3\)
full-band budget of #819 already gives \(p\ge3q\).
This excludes **same-class** mixing in this order;
different classes can still interact.
