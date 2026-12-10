# A scalar jet for actual partial-inversion collisions

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7569409153)),
#478/#479/#484–#486/#494/#496. Mathematical research, exploration.
#478 handles full reciprocal inversion. Here the involution fixes
one conductor factor and inverts the other. This case occurs in the
second inert sector of #496 and is not ordinary reciprocity \(z\mapsto
z^{-1}\). The result is an exact arithmetic isolation of that sector,
not a proof that its signed sum vanishes.

## 1. Differential identities for the actual pair

Fix odd \(n>1\), \(h=(n+1)/2\), and \(A=L F_n\) with
\(L=\operatorname{lcm}(1,\dots,n)\). Write a conductor \(d\mid n\)
as \(d=ab\), \((a,b)=1\), with \(b>1\). Use primitive roots \(u,v\)
of orders \(a,b\) and the partial involution
\(\tau:(u,v)\mapsto(u,v^{-1})\), which is defined over
\(\mathbb Q(\zeta_a)\). To derive polynomial identities, first take
\(v\) as a Laurent indeterminate and set \(y=v+v^{-1}\),
\(s=v-v^{-1}\), \(B=y^2-4=s^2\). Let
\[
 P=v^{-h}A(uv)+v^h A(u/v),\qquad
 sD=v^h A(u/v)-v^{-h}A(uv).
\]
These are integral polynomials in \(y\) over \(\mathbb Z[u]\), using
the usual trace and divided antisymmetric Chebyshev recurrences.
Let \(Q=Q_n(y)\) be the full trace polynomial satisfying
\((v^n-1)/(v-1)=v^{h-1}Q(y)\), and let
\[
 W=u^2+1-uy=(uv-1)(u-v)/v.
\]
Laurent differentiation gives
\[
 \begin{aligned}
 W(P'-hD)&=L u(u-1)Q,\\
 W(yD+BD'-hP)&=L u(u+1)(y-2)Q.                 \tag{1}
 \end{aligned}
\]
Indeed, \(v\,d/dv\) applied to the two normalized values gives,
besides their respective \(-h,+h\) terms, the terms
\(L u(v-1)Q/(uv-1)\) and \(L u(v-1)Q/(u-v)\).
Adding and subtracting, with \(v\,dy/dv=s\) and \(v\,ds/dv=y\),
gives (1). Here the harmonic derivative \(A'=L(1+\dots+X^{n-1})\)
and \(u^n=1\) are essential. In particular \(P'=hD\) is generally
**false for a genuinely partial** inversion.

There is also a stationary norm identity. For
\(H=P^2-BD^2=4A(uv)A(u/v)\), (1) gives
\[
 W H'=2L u Q\{(u-1)P-(u+1)(y-2)D\}.             \tag{2}
\]
The extra linear combination distinguishes partial inversion
from the full reciprocal formula \(H'=4L QD\) at \(u=1\).

## 2. A single scalar and its exact integral ideal

Put \(c=u+1\), \(e=u-1\), and define
\[
 R=cP-e(y+2)D,\qquad
 \Delta=2(u^2-1)-4hW.
\]
This is a single polynomial with leading coefficient \(2L\).
The particular combination cancels the two forcing terms in (1)
and gives the exact identities
\[
 \begin{aligned}
 c(y-2)R'&=-h eR+\Delta D,\\
 c(y-2)R''+(c+he)R'&=\Delta'D+\Delta D',
 \qquad \Delta'=4hu.                             \tag{3}
 \end{aligned}
\]
The first follows immediately by elimination from (1) and the
second is its derivative. At a genuine conductor place with
\(Q(y)=0\), take an odd rational \(p\nmid n\). Then \(c,y-2,B,W\)
are units in the local ring: reduction preserves the coprime odd
orders of \(u,v\), so \(u\ne-1\), \(v\ne\pm1\), and \(uv,u/v\ne1\).
If \(a>1\), also \(e\) is a unit. At this place,
\(D'=(hP-yD)/B\). One has the **all-depth equality of local ideals**
\[
                  (P,D)=(R,R',R'').             \tag{4}
\]
Containment from right to left follows from (3) and \(D'\in(P,D)\).
For the reverse containment there is an explicit Bézout identity,
without a depth case split. Write \(D'=\alpha R+\beta D\) after
substituting \(P=(R+e(y+2)D)/c\). In the ideal of the three scalar
jets, (3) gives \(\Delta D\) and
\(\Delta'D+\Delta D'\); the latter gives \(\Delta'D\) after
subtracting a combination of \(R,\Delta D\). Then
\[
 \Delta+(W/u)\Delta'=2(u^2-1)
\]
is a unit for \(a>1\), recovering \(D\) and then \(P\).
This proves (4) even for a prime below degree and even if \(p\mid h\)
in the genuinely partial case. When \(u=1\), use the first identity
and \(\Delta=-4hW\) for \(p\nmid h\); for \(p\mid h\) retain #478's
normalized \(P,D\) jets instead of unnormalized derivatives.

At these primes the minimum of the two valuations of
\(A(uv),A(u/v)\) is exactly the valuation of \((P,D)\):
the centered linear transformation is invertible since \(2,s,v\)
are units. Thus (4) reads the synchronized partial-reciprocal
valuation directly as the common depth in the scalar 2-jet, not
merely as simultaneous vanishing at residue level.

## 3. Exact above-degree multiplicities, including the exceptional line

Suppose now \(p>n\), so \(L,h\) are units; at a critical trace
\(Q\) has a simple root. Differentiating (1) at
\(P=D=P'=D'=Q=0\) gives
\[
 P''=Lu(u-1)Q'/W,\qquad
 D''=Lu(u+1)Q'/[W(y+2)].
\]
In particular in the partial case both \(P,D\) are exactly double,
so a triple root of the old \(P\) would miss this collision.
For the new \(R\), differentiating (3) twice gives
\[
 R'''=LuQ'\Delta/[W B].
\]
If \(\Delta\ne0\bmod p\), the root of \(R\) has exact order three.
If \(\Delta=0\bmod p\), the next derivative satisfies
\(c(y-2)R^{(4)}=3\Delta'D''\ne0\); its order is exactly four.
The coefficients \(3!\) and \(4!\) are units since \(p>n>1\);
the genuinely partial case has \(n\ge15\).

These descriptions can also recognize the good stationary locus
**without first imposing \(Q=0\)**. At any \(y\) where \(B,W\)
and \(c\) are units, a root of \(R\) of order at least three
forces \(P=D=0\) by (3): if \(\Delta=0\) use the second identity
and \(\Delta'\ne0\). If \(\Delta\ne0\), the same identity then forces
\(D'=0\) and (1) gives \(Q=0\). If \(\Delta=0\), differentiating
(3) once more shows that a fourth-order root is equivalent to
\(D'=0\), hence again \(Q=0\). There can be a spurious exact
triple root at the exceptional line when \(Q\ne0\); it must not
be counted. Thus at good primes the stationary partial collision
is exactly an order-three root off the line or an order-four
root on the line.

The exceptional line has its own small prior filter. At a
genuine pair put \(U=u+u^{-1}\). Then
\[
 \Delta/(2u)=u-u^{-1}+(n+1)(y-U).
\]
It never vanishes in characteristic zero at a critical trace:
for \(a>1\) the first term is nonzero purely imaginary and the
second real; if \(u=1\), use \(y\ne2\). Consequently the exceptional
primes lie in a nonzero explicit norm, or equivalently in the
norm of \((n+1)^2(y-U)^2-(U^2-4)\) after pairing \(u,u^{-1}\).
If \(p>n\) and the Frobenius has \(\tau\) as its involution,
let \(f_a=\operatorname{ord}_a(p)\) be odd and
\(f_b=\operatorname{ord}_b(p)\) even. An exceptional label forces
\(f_a=f_b/2\): the line puts \(y\) in \(\mathbb F_p(u)\);
multiplication by \(u\) makes \(u\) a root of a nonzero
quadratic over \(\mathbb F_p(y)\), hence the residual degree
ratio is at most two and odd. This further restricts where
the extra derivative is necessary at residue level.

## 4. A no-factorization cap and the missing global step

Let \(K=\mathbb Q(\zeta_{ab})\) and
\(F=K^\tau=\mathbb Q(\zeta_a,\zeta_b+\zeta_b^{-1})\).
At good places the diagonal ideal \(\mathfrak j_\tau=(P,D)\)
in \(\mathcal O_F\) can therefore be computed with the three
jets of \(R\). In particular the integer content of
\[
 N_{\mathbb Q(\zeta_a)/\mathbb Q}
 \operatorname{Res}_Y\!\bigl(Q_b(Y), R+T R'+T^2R''\bigr)
\tag{5}
\]
has at every odd \(p\nmid n\) the valuation of
\(N_{F/\mathbb Q}\mathfrak j_\tau\) for \(a>1\).
Here \(Q_b\) is the **primitive** trace cyclotomic polynomial
and the norm is the product on coefficients (one polynomial
per embedding). Indeed split the resultants over an unramified
completion at \(p\), divide each linear/quadratic-in-\(T\)
factor by its common power of \(p\), and multiply. The reductions
of the normalized factors are nonzero polynomials over a field,
so their product stays nonzero. Thus the coefficient content is
the sum of the exact depths, with the full residue-degree
multiplicities. This is a determinant/content recipe, not a
claim that the resulting integer is small.

The local diagonal now satisfies the familiar min subtraction
for **this** involution:
- At an inert prime of \(F\) in \(K\), the rational valuation
  of the oriented norm is twice the contribution of
  \(N_{F/\mathbb Q}\mathfrak j_\tau\).
- At a split prime the residual after subtracting twice its
  min depth is the weighted absolute imbalance.
This follows by counting the residue degree \(2\) in the
first case and the two separate valuations in the second.

For the oriented \(3,7\) family of #496, an inert prime of the
degree-six field over its cubic real field is either full
inversion or **7-only inversion** on any active conductor
divisible by 63; the two types correspond to the even and odd
powers in \(-2^j\bmod63\). For 7-only inversion take the
\(3\)-power conductor in \(a\), the \(7\)-power conductor in \(b\).
If \(p\) splits in the cubic \(E\) and is inert in the oriented
\(L/E\), the \(\tau\)-fixed field \(F\) contains \(E\) and
\(FL=K\). Locally \(K/F\) is inert in this sector,
and the exponents of \(N_{K/L}(A)\) on the \(L\)-labels equal
the exponents of \(N_{F/E}(\mathfrak j_\tau)\) on the
corresponding \(E\)-labels, because both use residue degree
\(f_K/2\) with the same common depth. The probe character then
equals the character of \(N_{L/E}\delta\) on \(E\).
Thus the new diagonal computes the **entire signed inert
contribution**, not merely the set of possible primes.
The former full-inversion formula of #478 handles the other
sector. The global missing step is to control these actual
signed norm ideals after the two inert sectors are separated,
or force a genuinely nonsquare split contribution. The actual
below-degree inert counterexamples of #496 forbid simply assuming
that every inert mark gives a rational witness.

### Why a congruence-only exclusion is not enough

In the real-silent part of #496, the two dyadic orientation
squareclasses over each \(E\)-label coincide. For any probe
\(\delta\) in \(L\), their total Hilbert test equals the test
against \(\beta=N_{L/E}\delta\). In particular a probe whose
relative norm is a square cannot give the required dyadic
signal, although it would be neutral over every unramified
inert odd prime.

There is a stronger obstruction to choosing a different
fixed probe of square **rational** norm. In fact let \(E\)
be any odd-degree abelian number field and \(B_0/\mathbb Q\)
a finite abelian extension containing it. If
\(\beta\notin E^{\times2}\) and
\(N_{E/\mathbb Q}\beta\in\mathbb Q^{\times2}\), let \(W_\beta\)
be the binary span of its conjugate squareclasses in \(E\).
The sum of the \(G_E=\operatorname{Gal}(E/\mathbb Q)\)
translates of the generator is zero by the norm condition.
Thus the odd-order averaging operator kills the entire
module. In the Kummer extension
\(M=E(\sqrt{\sigma\beta}:\sigma\in G_E)\),
the kernel \(V=\operatorname{Gal}(M/E)\) is the dual
of \(W_\beta\), on which averaging also vanishes.
Every \(v\in V\) is therefore the sum of the elements
\(v+\sigma v\), which are commutators with lifts of
\(\sigma\). Since the quotient by \(V\) is abelian,
the full commutator group is exactly \(V\). Consequently
\(M\cap B_0=E\).

For each fixed rational Frobenius class of \(B_0\) that
splits \(E\), all \(2^{\dim W_\beta}\) Kummer elements
are compatible; every nonidentity element gives a
negative symbol at some \(E\)-label. By
[Chebotarev](https://www.jmilne.org/math/CourseNotes/ANT301.pdf#page=148),
the conditional density of those arithmetic candidates
is \(1-2^{-\dim W_\beta}\). In the cubic setting a nonzero
norm-square probe spans dimension two, and \(M/\mathbb Q\)
has group \(A_4\); applying this to \(B_0=\mathbb Q(\zeta_{63})\)
gives density \(3/4\) in **each** of the six inert
congruence classes. At the inert prime upstairs the symbol
equals the residue character of \(\beta=N_{L/E}\delta\).
This does not count actual harmonic active primes. It
rules out removing an entire inert congruence class by
probe character alone; one has to use the actual
harmonic ideals.

For the explicit \(\beta=b_2/\sigma b_2\), the conditions
can even be tested by a rational quartic. The three
conjugates of \(b_2\) have polynomial
\(X^3-4665X^2+4014X-8\). The classes of their doubles
span the two-dimensional ratio space, as their dyadic
valuation words are precisely the three nonzero
augmentation vectors. The four even-sign sums of square
roots of the doubles, with product of the three roots
equal to 8, have polynomial
\[
 X^4-18660X^2-64X+86984676.
\]
At a split-in-\(E\) prime not dividing the polynomial
discriminant, the negative character at some label is
equivalent to factor degrees \(2+2\). In particular this
applies to the actual \(36847\) controls below. The
quartic is a filter for possible labels, and does not
decide whether they occur or cancel.

## 5. Actual controls and an infinite real-silent successful window

- **Genuine partial inversion above degree:** \(n=237,p=317\).
  The exact critical gcd is \(X^2+212X+247\), an irreducible
  orbit of order \(237=79\cdot3\). Its Frobenius fixes the
  79-part (\(u=212\bmod317\)) and inverts the 3-part
  (\(y=-1\)); it is not full conjugation. On that label
  \(\Delta=262\), \(P,D\) have order two and \(R\) order
  three. An independently lifted station has depth one.
  Multiplying all 78 split 79-label scalar jet polynomials
  modulo \(317^2\) gives coefficient content of depth
  exactly one, with exactly this label active. This is
  an actual example testing the general cap, not a Q3
  odd-square degree. The complementary/unit factors at
  this prime are both squares (26 and 70); its rational
  discriminant is nonsquare here because \(237\) itself
  has negative symbol.
- **Exceptional/synthetic:** take \(n=15,p=19,u=7,y=4\),
  on the line \(\Delta=0\). Taylor solutions with initial
  \(P=D=0\) and the actual \(Q\) forcing have orders
  \((2,2,4)\) in \(P,D,R\). Changing the forcing to 1
  gives the spurious order profile \((1,1,3)\).
  These local initializations are deliberately synthetic;
  they do not assert actual harmonic collisions at 19.
- Exact integer resultant contents of (5) and the
  \(P+TD\) equivalent agree away from \(2n\) for
  \((n,a,b)=(15,3,5),(21,3,7),(35,5,7),(45,9,5)\).

For the actual real-silent Q3 degree \(n=3^6 7^4=1750329\),
check the prescribed nine conductor-63 classes through degree
from #496 (the three split classes and the two sets of three
inert classes). Primes above \(n/2\) have a single leading
denominator term and cannot have a singular orbit. Below
that cutoff the exact short-log critical gcds (5769 split,
5775 full-inert and 5830 partial-inert primes) give **no**
conductor-divisible-by-63 hits in either inert sector. There
are six split hits; the full critical gcd at each is just
one linear root, not merely one retained root. The direct
mod-\(p^2\) harmonic lift and exact oriented probe reductions
are:
\[
\begin{array}{r|r|r|r|c}
p&\text{root order}&\text{root}&\text{first normalized digit}
   &\text{symbol of }\xi/\sigma\xi\\ \hline
883&441&881&748&-\\
4159&63&3458&3337&+\\
5419&63&5244&4288&+\\
47629&567&29341&16291&+\\
388963&194481&309821&362860&-\\
734707&21609&734705&567457&-
\end{array}
\]
At a split label with primitive \(63\)-root \(w\), the chosen
embedding uses \(\sqrt{-7}=1+2(w^9+w^{18}+w^{36})\).
The automorphism \(\sigma\) rotates the real periods by 5
while keeping this square root fixed; it is lifted by
\(-5\) modulo 63. This matters: the real norm of the probe
alone does **not** determine its sign on a split orientation.
Every displayed hit is a rational odd-valuation witness
at this \(n\), and three are picked up by the actual oriented
probe. Thus the entire signed deficit of #496 at this
real-silent degree is already supplied by below-degree split
prime columns.

The first row proves an infinite subfamily in the real-silent
tower \(n=3^6 7^{2b}\). The seed has leading 883-adic exponent
\(e=2\) and \(\lfloor n/883^{e-1}\rfloor=2\cdot883+216\).
For every exponent \(b\) with Q3 and the same second leading
cutoff at \(e\ge2\), the short log has its unique critical
root \(-2\) of order 441. The coefficient fold gives
\(883^e F_n(\omega(-2))=883\cdot748\bmod883^2\), so its depth
is exactly one, with no competing singular critical root.
The formula holds for all these windows since the lift has
order dividing \(883-1\) and only the leading two denominator
layers survive. The binary and 883-adic logarithmic phases of
\(3^6 49^b\) recur arbitrarily close to the seed along
unbounded \(b\), so both strict windows recur infinitely
often. This is an actual successful subfamily of the
real-silent family, not a uniform selector for that family.

### Enlarging the actual 883 window

For any odd square \(n=s^2\) with \(21\mid s\), \(p=883\nmid n\),
and \(2p^e\le n<3p^e\), the unique singular critical root is
\(-2\) of order 441. There are no such degrees at \(e=1\).
Put \(r=\lfloor n/p^{e-1}\rfloor-2p\). At \(e\ge2\)
the first digit of \(p^e F_n(\omega(-2))\) is
\[
 C_r=597+4\sum_{j=1}^r(-2)^j/j \pmod {883}.
\]
Here "first digit" means the residue after division by \(p\).
With \(z=\omega(-2)=244589\bmod p^2\), group the two
denominator layers to get
\(z+z^2/2+p(1+z)\sum_{j=1}^{p-1}z^j/j+
p z^2\sum_{j=1}^r z^j/j\). The full short log is 9
and the initial numerator is \(527151=597p\).
The only zero cutoff of \(C_r\) is 636, so all other
cutoffs have odd valuation.

At a singular band-2 prime the normalized complementary
unit is **exactly** \(-n/3\bmod p\) for any odd square
\(n\) with \(p>3,p\nmid n\). Indeed differentiating
\(X^n-1\) at \(z_0=-2\) gives
\(\prod_{\xi\ne1,z_0}(\xi+2)=-n/6\). Multiplying by the
monomial product \(z_0^{-1}\) and \(2^{-(n-2)}\)
gives \(n/(3\,2^n)=-n/3\bmod p\). Frobenius merely
permutes the factors. At 883 this unit is a square
since the squareclass \(-3\) is a square there.
Thus no complementary computation is needed to test
the higher angular digit.

At \(r=636,e\ge3\), put \(s_1=\lfloor n/p^{e-2}\rfloor\bmod p\).
The next normalized digit is
\[
 B_{s_1}=85+613\sum_{j=1}^{s_1}(-2)^j/j\bmod 883.
\]
To see this group the indices \(k p^{e-2}\) into
\(p^2\mid k\), \(p\mid k\) but \(p^2\nmid k\), and
\(p\nmid k\), this time using \(z=542908133\bmod p^3\).
The initial numerator at \(s_1=0\) is \(66273565=85p^2\),
and the final incomplete block has multiplier 613.
The table has 422 nonsquare digits and just two zero
digits, at 182 and 505. A nonsquare digit gives a
rational local obstruction with even valuation.

The exceptional interval for \(e=2\) is
\([2120966,2121849)\), strictly between \(1456^2\) and
\(1457^2\), so contains no square. For \(e=3\) it is
\([1872812978,1873592667)\), containing just one square
with odd root divisible by 21: \(43281^2=1873244961\).
Its \(s_1=489\) and \(B_{489}=483\), a nonsquare.
Thus the **entire second and third band-2 scales** at
883 are solved under the stated degree condition,
with later scales retaining precisely indicated exceptions
to the digit test. This does not give a universal
pointwise prime selector.

Replay `python3 Yamamura/Research/check_partial_inversion_jets.py`
under Python 3.12, SymPy 1.14 and python-flint 0.9.
Lean checks the unit Bézout/ideal recovery, derivative
eliminations and finite arithmetic including the 1982-term
883 residue; the field/norm and root multiplicity bridges
are written proofs. For a universal proof it remains to
control the actual signed inert caps and genuine split
collisions, or to force a different rational witness when
the exhibited windows fail.

## 6. Actual 7-only angular counterexample

[At \(p=36847\)](../failures/q3-partial-inert-angular-rescue.md)
two exact Q3 degrees \(3^{260}7^{204}\) and \(3^{1738}7^{72}\)
have the same unique marked orbit of order 441, degree two,
depth one, with **7-only inversion**. The new scalar jet
recovers the first actual paired depth at this below-degree
prime. The rational angular unit is a square in the first
degree and a nonsquare in the second. Thus the finer invariant
isolates the correct arithmetic source, but does not assign
a uniform rational angular sign. In particular the failed
full-inversion rescue principle of #496 cannot be repaired
simply by restricting it to the other inert involution.
The companion exact replay produces both signs without
factoring a full cyclotomic norm.

## Lean verification status

`Yamamura.Research.PartialInversionJets` compiles under Lean 4.36 and is kernel-checked: the explicit Bézout combination removing exceptional-line ambiguity, exact scalar span/jet ideal recovery, cancel jet forcing, stationary norm jet algebra, and finite arithmetic including the 883 digit rows and inert residue symbols. Registered as graph node `partial-inversion-jets-input`. Cyclotomic field and local squareclass transfer arguments remain written proofs.
