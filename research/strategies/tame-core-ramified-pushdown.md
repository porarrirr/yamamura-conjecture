# Exact ramified pushdown compatibility at an odd square

[Scope on #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7657303922),
exploration at the fixed target. Extends [#834](https://github.com/porarrirr/yamamura-conjecture/pull/834):
its degree-prime term was specified by separate ramified Hilbert and
Hasse computations. The formula below reduces every **nonidentity**
ramified fibre at **arbitrary depth** to an explicit parity-weighted
character of its projected tame root. The shallow trace-form transfer
of [#704](https://github.com/porarrirr/yamamura-conjecture/pull/704)
then gives an even shorter computation including the identity fibre.
The pure \(p\)-power part is reduced as well, by a separate exact trace calculation. The actual harmonic values then remove **all wild-field evaluations** from the local-square compatibility condition, at arbitrary depth. It is not an unconditional square exclusion.

## Formula

Let \(n=s^2\) be an odd strict-Q3 square. Use the actual constant-one
\(F_n\), \(A=L_n F_n\), and the trace forms \(U,V\) of #693, represented
by the weights \(A(z),(1-z)A(z)\) on nonidentity \(n\)-th roots.
For each odd degree prime \(p\mid s\), write
\[
  a=v_p(n),\quad P=p^a,\quad m=n/P,\quad E=\lfloor\log_p n\rfloor .
\]
Choose one representative \(y\) from each Frobenius orbit of the tame
\(m\)-th roots, in its unramified field \(K_y/\mathbf Q_p\).
Let \(k_y\) be its residue field and \(f_y=[k_y:\mathbf F_p]\).
For \(0\le j\le a\) choose \(t_j\) of exact order \(p^j\) and put
\[
 D_{y,j}=v_{K_y(t_j)}(A(yt_j)),\qquad
 T_y=\sum_{j=0}^{a}D_{y,j}\pmod 2\quad (y\ne1).
\]
The valuation on each extension is normalized by its uniformizer.
Use \(T_1=\sum_{j=1}^{a}D_{1,j}\bmod2\), omitting the identity root,
and let \(\rho_{p,1}\) be the Hasse *ratio bit* for the two restricted
forms on the nonidentity **pure \(p\)-power** torsion (not on the
mixed fibres). Write \(\chi_k\) for the additive squareclass bit of
a nonzero residue in \(k\). Define
\[
  \tau_y=\frac{\operatorname{ord}(y)}
                 {\gcd(\operatorname{ord}(y),s)}.
\]
For \(b\) prime to \(s\), the exact degree-prime term in the
global absolute-word equation of #834 is
\[
  \boxed{\ 
   C_p(b)+\rho_p=\rho_{p,1}+T_1\chi_{\mathbf F_p}(b)
       +\sum_{y\ne1}T_y\chi_{k_y}(1-\bar y^{b\tau_y}) .
  \ }
\]
This does not assume a locally square determinant or bounded depths
at any \(y\). If the full determinant is locally square, then
\(T_1=\sum_{y\ne1} f_yT_y\bmod2\). The right side can then be written
\[
    \rho_{p,1}+
       \sum_{y\ne1}T_y\chi_{k_y}\bigl(b(1-\bar y^{b\tau_y})\bigr).
\]
Thus the degree-prime contribution is an explicit additional
profile in the simultaneous exclusion, *not* a constant determined
by evaluating the old Hasse ratio at that prime.

## Hasse reduction without shallow depths

Fix \(y\ne1\). Throughout its wild fibre the quotient
\((1-yt_j)/(1-y)\) is a square since its residue is 1. Therefore
over \(K_y\) the second form is the first fibre form scaled by the
**single unit** \(u_y=1-y\). Diagonalize the first fibre form there
with entries \(p^{e_i}c_i\), \(c_i\) a unit. Transferring each diagonal
entry to \(\mathbf Q_p\) gives \(f_y\) diagonal entries of exponent
\(e_i\), because the unit trace pairing in an unramified extension is
unimodular. After the twist the product of their unit coefficients
changes by \(N_{K_y/\mathbf Q_p}(u_y)\).

Write \(r\) for the sum of all the \(\mathbf Q_p\) diagonal exponents
in the union of the nonidentity tame fibres. The odd-place diagonal
Hilbert formula places the exponent \(r-e_i\) on this block's unit
norm character. The \(r\) terms cancel: the product of the twisting
determinants is
\((\prod_{y\ne1}N_{K_y/\mathbf Q_p}(1-y))^P=m^P\), a square since
\(m\) is an odd square. The exponent left on \(\chi_{k_y}(1-\bar y)\)
is \(v_p(\det_{K_y} B_y)\bmod 2\), for the first fibre form \(B_y\).
This determinant has valuation
\(\sum_{j=0}^a D_{y,j}+\sum_{j=1}^a p^{j-1}(j(p-1)-1)\).
Indeed the extensions are totally ramified so the norm has valuation
\(D_{y,j}\), and the second summand is the different exponent for
\(\mathbf Q_p(\mu_{p^j})/\mathbf Q_p\), unchanged by unramified base
change. The displayed different follows from differentiating
\(\Phi_{p^j}(X)=(X^{p^j}-1)/(X^{p^{j-1}}-1)\) at \(t_j\), using the
integral power basis from the Eisenstein polynomial
\(\Phi_{p^j}(1+X)\). Every such exponent is odd, and their number
\(a\) is even. The exponent is therefore \(T_y\).

The identity pure fibre has twisting determinant ratio \(P\), a
square (evaluate the geometric sum at 1). Its orthogonal coupling
to the other fibres does not change the Hasse ratio: both products
of fibre twisting determinants are squares. It contributes exactly
\(\rho_{p,1}\). The same determinant computation and the even
number of odd different exponents give full determinant valuation
parity \(T_1+\sum_{y\ne1}f_yT_y\). The form normalization in #693
changes neither result.

## Unit term

In a field above \(p\), the unit Hilbert symbol
\((A, U_c)_v\) is the residue character of \(U_c=(1-z^c)/(1-z)\)
to the exponent \(v(A)\). If \(y=1\) its residue is \(c\bmod p\),
which equals \(b\bmod p\) for every lift \(c=b+ks\) used in #834.
There are an odd number of lifts; the identity unit term is
\(T_1\chi_{\mathbf F_p}(b)\).

For \(y\ne1\) apply the exponent-fibre product identity of #834 in
conductor \(\operatorname{ord}(y)p^j\). Its pushdown exponent is
\(\tau_y p^{\max(j-a/2,0)}\). Frobenius on \(k_y\) preserves the
quadratic character, so the prime-power factor in this exponent
is immaterial. The two unit characters at every \(j\) are therefore
\(\chi_{k_y}(1-\bar y^{b\tau_y})\) and \(\chi_{k_y}(1-\bar y)\).
Their sum is multiplied by \(D_{y,j}\), and summing leaves \(T_y\).
Adding the Hasse bit cancels the second character. If the local
determinant is square, use the parity relation above and
\(\chi_{k_y}(b)=f_y\chi_{\mathbf F_p}(b)\) to absorb the identity unit term.

## Pure fibre: eliminate the last Hasse symbol

For \(1\le j\le a\) put \(\pi_j=1-t_j\) and let
\(u_j\in\mathbf F_p^\times\) be the residue of
\(A(t_j)/\pi_j^{D_{1,j}}\). The remaining bit is exactly
\[
 \boxed{\ \rho_{p,1}
       =\sum_{j=1}^{a}\chi_{\mathbf F_p}(u_j)
         +\chi_{\mathbf F_p}(-1)T_1 .\ }
\]
Thus the complete degree-prime correction uses **only** the
valuation and first nonzero residue in the pure factors, and the
total valuation parity in each nonidentity tame fibre. The identity
term in the first boxed formula can equivalently be written
\(\sum_j\chi_{\mathbf F_p}(u_j)+T_1\chi_{\mathbf F_p}(-b)\).
There is no exceptional depth after this replacement.

Here is the quadratic-form computation. Any weight of valuation
\(D_{1,j}\) and unit residue \(u_j\) is in the squareclass of
\(\pi_j^{D_{1,j}}\tilde u_j\), for any rational \(p\)-adic unit lift
\(\tilde u_j\). The trace form weighted by \(\pi_j\), or by
\(\tilde u_j\pi_j\), is hyperbolic: \(t_j^{-1/2}\) is a square
and makes \(\pi_j\) anti-invariant under complex conjugation on
the cyclotomic field, namely \(t_j\mapsto t_j^{-1}\). The subfield
fixed by this involution is half-dimensional isotropic.
By contrast, the **unweighted** trace on exact order \(p^j\) has Witt
class \(\langle p^j,-p^{j-1}\rangle\). To see this, the trace on the
cyclic algebra with all \(p^j\)-th roots has one line of weight
\(p^j\) and hyperbolic inverse pairs in the cyclic monomial basis.
Subtract the same identity for the algebra with all \(p^{j-1}\)-th
roots using the actual orthogonal decomposition by orders.

Each \(j\) consequently assigns a binary block
\(\tilde u_j\langle p^j,-p^{j-1}\rangle\) to \(U\) when
\(D_{1,j}\) is even, and to \(V\) when it is odd. The other form at
that \(j\) is hyperbolic. For either complete pure form, put \(S\)
for its assigned indices, \(k=|S|\), and \(h=(P-1)/2\) for the
half-rank (divisible by four). Each binary block has determinant
\(-p\) up to squares and Hasse bit
\(\chi_{\mathbf F_p}(u_j)+[j\text{ odd}]\chi_{\mathbf F_p}(-1)\)
by the tame Hilbert formula. Each pair of binary blocks gives
a factor of bit \(\chi_{\mathbf F_p}(-1)\), and their coupling to
the \(h-k\) hyperbolic planes gives \(k(h-k)\) such factors.
Summing the Hasse bits for \(U,V\) gives, in addition to
\(\sum_j\chi_{\mathbf F_p}(u_j)\), the coefficient
\[
   a/2+\binom{k_U}{2}+\binom{k_V}{2}
       +k_U(h-k_U)+k_V(h-k_V)
       \equiv k_U k_V\equiv T_1\pmod2
\]
on \(\chi_{\mathbf F_p}(-1)\). This proves the formula.
Independently, the pure determinant itself is square exactly when
\(T_1=0\), since its squareclass is \((-1)^h p^{k_U}\) and \(h\)
is even. This does **not** determine its Hasse ratio, even on
that square locus; the unit bits in the box are still needed.

## The actual harmonic weight: reduce the entire pure fibre to \(F_n(1)\)

The pure angular product has a further simplification specific to
the harmonic coefficients, not true for arbitrary local weights.
Write
\[
 W=p^E F_n(1),\qquad w=v_p(W),\qquad c=\operatorname{ac}_p(W),
 \quad K_j=E+a-2j+1,\quad e_j=\varphi(p^j).
\]
Here \(\operatorname{ac}_p\) is the first nonzero residue after
dividing by the indicated power of \(p\). For \(\pi_j=1-t_j\), the
actual harmonic **difference** has exact leading term:
\[
  v_{\pi_j}\bigl(p^E(F_n(t_j)-F_n(1))\bigr)
       = e_j K_j+p^{j-1},\qquad
  \operatorname{ac}_{\pi_j}\bigl(p^E(F_n(t_j)-F_n(1))\bigr)
       =(-1)^{K_j}m \quad\bmod p.
\]
In particular this valuation is odd. The derivation is as follows.
For \(r=v_p(k)<j\), group \(k=p^r u\) by the unit residue
\(b=u\bmod p^{j-r}\). Each progression has exactly \(p^{a-j}m\)
members. If \(h\ge1\), \(b\) is a unit and \(t\ge0\), then
\[
 \sum_{\ell=0}^{p^t m-1}\frac1{b+p^h\ell}
       \equiv \frac{p^t m}{b}\pmod {p^{t+1}} .
\]
To prove it for \(m=1\), pass from \(p^t\) to \(p^{t+1}\) terms by
shifting each term by \(p^{h+t}i\), \(0\le i<p\). The linear
difference summed in \(i\) is divisible by \(p^{h+t+1}\),
because \(p\mid\sum_i i\); the quadratic error is divisible by
\(p^{2(h+t)}\). Both precisions are at least \(p^{t+2}\).
Then split the general sum into \(m\) blocks, each with the same
normalized residue modulo \(p\).
The resulting coefficient at order \(r\) has a factor
\(p^{E-r+a-j}\). The highest relevant \(r=j-1\) gives \(p^{K_j}\);
every other order has at least one additional factor \(p\).
For that highest order set \(T=t_j^{p^{j-1}}\).
The reduction of the remaining sum is
\(m\sum_{b=1}^{p-1}(T^b-1)/b\); it has first term
\(m(1-T)\), since its derivative at \(1\) is \(-m\bmod p\).
The terms beyond it have strictly higher valuation
(each coefficient error still multiplies \(T^b-1\)).
Finally \((1-T)/\pi_j^{p^{j-1}}\equiv1\) and
\(p/\pi_j^{e_j}\equiv-1\) in the residue field, from the binomial
formula and the Eisenstein polynomial of \(\pi_j\), respectively.
This proves both leading-term claims.

The leading term of \(W\) at \(\pi_j\) has valuation \(e_jw\);
it cannot tie the displayed term. Thus \(D_{1,j}\) is odd exactly
when \(w>K_j\). For the normalized weight \(p^EF_n\), its angular
unit then has bit \(\chi_p((-1)^{K_j}m)\); otherwise its bit is
\(\chi_p((-1)^w c)\). The common unit multiplying this weight to
obtain \(A\) cancels in the sum of \(a\) unit characters.
Since \(m\) is a square, all deep-index bits are
\((E+1)\chi_p(-1)\), and the number of shallow indices has the
same parity as the number of deep indices. Therefore the exact
pure Hasse ratio is
\[
   T_1=\#\{1\le j\le a:w>K_j\}\bmod2,\qquad
   \boxed{\ \rho_{p,1}=T_1\,\chi_p((-1)^{w+E}c).\ }
\]
In particular **if the pure determinant is square, its Hasse
ratio is trivial for the actual \(F_n\)**. This is stronger than
the arbitrary-weight formula and needs no shallow-depth assumption.
It is a statement about the pure subform, not about all locally
square primes of the full determinant.

There is a small necessary condition even for an odd pure depth:
if any \(w>K_j\), then \(H_m=\sum_{i=1}^m1/i\in p^2\mathbf Z_p\).
Indeed the smallest threshold is \(K_a=E-a+1\).
Modulo \(p^{E-a+2}\), only the denominators divisible by \(p^{a-1}\)
remain, and the constant is zero since \(a\ge2\). Hence
\(W\equiv p^{E-a+1}H_{pm}\pmod{p^{E-a+2}}\).
The complete residue blocks of terms with \(p\nmid k\) give
\(H_{pm}-H_m/p\in p\mathbf Z_p\). Thus \(w>K_a\) is actually
equivalent to \(H_m\in p^2\mathbf Z_p\). No assertion is made
that this harmonic congruence never occurs at an odd square.

## All nonidentity wild depths from a tame evaluation

There is also a harmonic leading-term calculation for \(y\ne1\).
Put \(w_y=v_p(p^E F_n(y))\) and, in the residue field, let \(h_y\)
be determined by the **full** finite logarithm
\(J(Y)=\sum_{b=1}^{p-1}Y^b/b\) as follows:
\[
 h_y=\begin{cases}
 1 & J(\bar y)\ne0,\\
 2 & J(\bar y)=0,\ \bar y\notin\mathbf F_p,\\
 3 & J(\bar y)=0,\ \bar y\in\mathbf F_p .
 \end{cases}
\]
This is intrinsic to the tame orbit. In the last two cases \(p\ge5\):
at \(3\), \(J(Y)=Y-Y^2\) and there are no nonidentity zeroes. In
all cases \(1\le h_y<p-1\). For \(j\ge1\) write \(L_j=E+a-2j+2\).
Then the exact \(\pi_j\)-adic depth is
\[
 v_{\pi_j}\bigl(p^E(F_n(yt_j)-F_n(y))\bigr)
       = e_j L_j + h_y p^{j-1}.
\]
Consequently
\[
 D_{y,0}=w_y,\qquad
 D_{y,j}=\min(e_jw_y,\ e_jL_j+h_y p^{j-1})\quad(j\ge1),\qquad
 T_y=w_y+h_y\#\{1\le j\le a:w_y>L_j\}\pmod2.
\]
All depths in the ramified correction are thus determined in
unramified fields. This also raises the shallow comparison gap
for nonidentity roots in #704 by one, from \(E-a+1\) to \(E-a+2\).

To prove the depth, repeat the denominator grouping of the pure
calculation. In a block \(k=p^r b+p^j\ell\), the extra weight is
\(y^{p^r b}\omega^\ell\), where \(\omega=y^{p^j}\ne1\) has order
dividing \(m\). Write \(B=p^{a-j}m\) and \(h=j-r\). Then
\[
 \sum_{\ell=0}^{B-1}\frac{\omega^\ell}{b+p^{h}\ell}
       \equiv-\frac{p^{h+a-j}m}{b^2(\omega-1)}
                       \pmod {p^{h+a-j+1}}.
\]
Indeed \(S_k=\sum_{\ell=0}^{B-1}\omega^\ell\ell^k\) has
\(S_0=0,\ S_1=B/(\omega-1)\), and, for \(k\ge1\),
\((\omega-1)S_k=B^k-\omega\sum_{r<k}\binom{k}{r}S_r\).
Thus \(B\mid S_k\) in the unramified integer ring since
\(\omega-1\) is a unit. Geometric expansion of each reciprocal
shows that the \(k=1\) term gives the displayed leading residue
and the \(k\ge2\) terms are all divisible by
\(p^{2h+a-j}\). After the normalization \(p^E\), the group's
base exponent is \(E+a-2r\), so \(r=j-1\) uniquely gives
the smallest one \(L_j\).

For \(Y=\bar y^{p^{j-1}}\) and \(T=t_j^{p^{j-1}}\), the leading
residue polynomial at this order is
\(-m/(Y^p-1)\sum_{b=1}^{p-1}Y^b(T^b-1)/b^2\).
As a polynomial in \(1-T\), its coefficients up to order three,
omitting \(-m/(Y^p-1)\), are
\[
  -J(Y),\qquad \tfrac12(S_0'-J(Y)),\qquad
       -\tfrac16(S_1'-3S_0'+2J(Y)),
 \quad S_i'=\sum_{b=1}^{p-1}b^iY^b ,
\]
where the third is needed only for \(p\ge5\). For \(Y\ne1\),
\(S_0'=(Y^p-Y)/(Y-1)\); when \(Y\in\mathbf F_p\) it vanishes
but \(S_1'=-Y/(Y-1)\ne0\) by differentiating the geometric
sum. Thus the first nonzero coefficient is exactly the one at
\(h_y\). The Frobenius change from \(\bar y\) to \(Y\) preserves
which coefficients vanish. Since \(h_y<p-1\), this term comes
strictly before one extra \(p\), so the coefficient errors and
all lower denominator orders cannot affect it. Replacing
\(1-T\) by \(\pi_j^{p^{j-1}}\) preserves its leading residue,
as in the pure calculation. The inequality \(h_y<p-1\) also
rules out a tie when adding back the scalar \(p^E F_n(y)\).

In particular the exact degree-prime term, **under the full
local-square hypothesis at \(p\)**, can now be written solely on
these tame fibres:
\[
 C_p(b)+\rho_p
   =\sum_{y\ne1}T_y\,
        \chi_{k_y}\!\left(b(-1)^{w+E}c(1-\bar y^{b\tau_y})\right).
\]
Here \(c,w\) are from the single evaluation \(F_n(1)\); both
\(T_y\) and \(\tau_y\) are determined without adjoining wild roots.
If every \(T_y\) is zero, the full local-square hypothesis forces
the entire degree-prime word to vanish, with no depth restriction.

### Recover both original Hasse signs, not just their ratio

The argument also specifies the angular unit in each mixed fibre.
Let \(\beta\) be the coefficient at \(h_y\) in the residue polynomial
above, **including** \(-m/(Y^p-1)\). When \(w_y>L_j\), the
first nonzero residue of the normalized weight is \((-1)^{L_j}\beta\)
after dividing by \(\pi_j^{D_{y,j}}\). Otherwise it is
\((-1)^{w_y}\operatorname{ac}_p(p^E F_n(y))\). Both follow from
\(p/\pi_j^{e_j}=-1\) in the residue field. Thus at every \(j\)
write the normalized weight in its squareclass as
\(\tilde u_{y,j}\pi_j^{D_{y,j}}\), with \(u_{y,j}\) this residue
and \(\tilde u_{y,j}\) any unit lift in \(K_y\).

For a mixed fibre and \(j\ge1\), the two local forms over \(K_y\)
have the Witt classes of
\[
 \begin{cases}
  \tilde u_{y,j}\langle p^j,-p^{j-1}\rangle,\quad
  (1-y)\tilde u_{y,j}\langle p^j,-p^{j-1}\rangle
     & D_{y,j}\text{ even},\\
  0,\quad0 & D_{y,j}\text{ odd}.
 \end{cases}
\]
They have the actual dimension \(e_j\); supplement the binary
representatives with the corresponding number of hyperbolic planes.
This is the same cyclic trace and anti-invariant calculation as
for the pure fibre, now over \(K_y\); the \(V\) weight multiplies
by the scalar unit \(1-y\) up to a square. At \(j=0\) use the two
actual lines on \(K_y\). At \(y=1\) instead use the two allocations
of binary blocks from the pure formula. Transferring back from
\(K_y\) just transfers each diagonal line to an unramified trace
form (and each hyperbolic plane to \(f_y\) hyperbolic planes).
For a diagonal line \(p^d u\) its unit trace determinant has the
squareclass of the unramified trace discriminant times \(N(u)\),
and all \(f_y\) exponents are \(d\). These unit determinants and
exponents suffice for the ordinary odd-place diagonal Hilbert
formula, including couplings between fibres. This gives the local
square test **and both signs** at every degree prime in terms of
tame values, even past both shallow gaps. On the local-square
locus the two signs are unaffected by the common clearing unit.


## Shallow computation and two sharp actual controls

By the termwise argument of #704, if
\(d_y=v_p(p^E F_n(y))\le E-a+1\), then
\(A(yt_j)/A(y)\) is a square with residue 1 for all \(j\);
in particular \(D_{y,j}=\varphi(p^j)d_y\) (and \(\varphi(1)=1\)).
The same proof at 1 gives \(T_1=0\) and \(\rho_{p,1}=0\):
the critical pure trace is hyperbolic after removing the identity
line, and the weight \(1-t\) is anti-invariant under inversion
after multiplying by the square \(t^{-1/2}\). The fixed part of
each nonidentity cyclotomic component is half-dimensional
isotropic for that weight. Thus in the shallow range the whole
degree-prime term is the tame absolute word with depths \(d_y\).
In particular it vanishes if all nonidentity shallow depths are
even, without requiring the normalized weight to be a unit at 1.

* At actual degree \(n=30081^2=904866561\) and \(p=37\), the sole
  tame contacts are \(34,33\) (both order 9), each at depth one
  with leading units \(26,2\). Here \(a=2\), \(m=660969\); the
  regular norm unit is \(32\). The full normalized resultant has
  valuation \(2738\) and leading unit \(36\), so the discriminant
  is locally square; the two Hasse signs are **\((-1,+1)\)**.
  Nevertheless the degree-prime correction is identically zero:
  both roots push to order 3 and each pushdown absolute character
  is trivial for every allowed exponent. In particular the local
  Hasse ratio bit 1 cancels exactly against the ramified unit bit.
  The same degree has an independent nonsquare unit \(5\) at \(7\),
  with no stationary contacts there; it is not a counterexample.
* At actual degree \(3591^2\) and \(p=19\), the sole tame contacts
  are \(17,7\) (order 9 and 3), both depth one with leading units
  \(18,4\). The regular norm unit \(8\) gives full normalized
  valuation \(722\) and square unit \(6\); both Hasse signs are
  \(+1\). The degree-prime word is nevertheless **nonconstant**:
  bit 0 at \(b=1\) and bit 1 at \(b=4\). So a prime which is locally
  square and neutral in **both** original signs cannot simply be
  discarded in the augmented global word. The same degree has a
  nonsquare unit \(6\) at \(11\) without a stationary contact.

The full critical resultants in the examples follow from #704:
after the shallow transfer their valuations are \(P\) times the
sum of the two nonidentity depths, and their squareclasses,
including units, are the unramified-core ones. The Hasse signs
on the core follow by the two split odd-depth diagonal entries;
the remaining diagonal entries have exponent zero. Scaling
back from \(p^E F_n\) to \(A\) is by a common unit and does not
change either sign in the even-valuation, rank-\(0\bmod8\) situation.
The regular unit calculation uses the leading harmonic polynomial
raised to a Frobenius power on the torsion, which does not change
the product.

## Effect on the remaining obligation

The corrected global word now combines explicit projected profiles
at unramified and ramified rational primes; the pure identity-fibre
bit is determined by the single rational evaluation \(F_n(1)\). In particular, if all the nonidentity tame fibres have even total depth at a degree prime where the full determinant is square, that prime’s entire correction is zero, at arbitrary depth. If all collision words
cancel in these coordinates, including these ramified terms, then
the unconditional global right side 1 forces an odd valuation
at a noncollision, unramified place. Neither local squareness
nor the two Hasse products alone implies that cancellation of
profiles. The examples give both directions of the warning.

Replay `python3 Yamamura/Research/check_tame_core_ramified_pushdown.py`
with python-flint. The script independently checks short and large
regular resultants, full stationary support on the tame roots,
the depth-one residues and the two independent no-contact units.
It also diagonalizes actual cyclotomic trace matrices for varying
exact weights on the pure factors, including square determinants
with nontrivial pure Hasse ratio. The subsequent actual harmonic difference identity is independently tested by exact arithmetic in the Eisenstein power basis.
Lean proves the finite cancellation identity, square-valuation
redistribution, different parity and exact modular sign certificates.
The transfer of trace forms and number-field Hilbert identities are
paper arguments. Target, result, proof graph, and verifier are unchanged.
