# Transfer actual Q3 primitive angular support to a real ideal character

[Scope #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7652505560).
This is a written reciprocity proof, with exact arithmetic
and a Lean-checked algebra layer. It uses the inverse
primitive ideal of #791, and explains the residual
odd-gap angular product in terms of actual half-degree
coefficients. It is not a proof of the arbitrary Q3 case.
Relevant earlier routes: #766 and #771 on angular Hasse
probes; #788–#793 on quadratic content and its limits.

Let \(n\) be strict Q3, \(M=2^{\lfloor\log_2 n\rfloor}\ge8\),
and \(d>1\) be an odd divisor of \(n\). Write
\(z=\zeta_d\), \(K=\mathbf Q(z)\), \(F=K^+\),
\(t=z+z^{-1}\), \(\delta=2-t\). Put \(A=L_nF_n(z)\),
\(B=M F_n(z)z^{-M}\), and \(\lambda=L_n/M\), so
\(A=\lambda z^M B\) and \(\lambda\) is a positive odd
integer. Both weights are nonzero. For either weight
\(a=U+zV\), write
\[
 S=U+V,\qquad D=N_{K/F}(a)=U^2+tUV+V^2,\qquad
 \mathfrak b=(U,V)\subset F .
\]
The real ideal for \(A\) is integral, and the one for
\(B\) may be fractional. Multiplication by an odd-order
power of \(z\) is an invertible real-basis change with
determinant 1, so \(\mathfrak b_A=\lambda\mathfrak b_B\).
The primitive ideal \(\mathfrak c=(a)/\mathfrak b\mathcal O_K\)
is the same for both weights. These are coefficient
coordinates in \(1,z\) over \(F\), not individual angular
branch labels in a quadratic subfield.

Let \(\Theta_d\) be the product of the quadratic
characters of \(1-z\) at the odd primes of \(K\)
where \(\mathfrak c\) has odd valuation, omitting
primes where \(\delta\) is not a unit. This omits no
odd prime for mixed conductor, and omits the one
degree prime for a prime-power conductor. It is an
actual primitive angular marker, not a rational
quadratic character of the residual scalar norm.

## 1. Local transfer to two real pivots

At a prime \(P\) of \(F\) of odd residue characteristic
with \(\delta\) a unit, the quadratic extension
\(K/F=F(\sqrt{-\delta})/F\) is split or unramified.
Normalize the two coordinates by their common
valuation \(m=v_P(\mathfrak b)\), and denote the
primitive local coordinates by \(U',V',S'=U'+V'\);
the nonzero residue coordinate is a unit. The
primed \(D'\) differs from \(D\) by a square.
There are four cases:

1. If \(D'\) has positive valuation, the extension
   splits and exactly one of the two weights survives
   with positive depth. Both \(V'\) and \(S'\) are units:
   at the vanishing coordinate \(S'=(1-z)V'\) in the
   residue field. Thus its total marker is precisely
   \((D',S'V')_P\), the quadratic Hilbert symbol.
2. If \(V'\) has positive valuation, \(D'\) is a
   unit square by \(D'\equiv U'^2\), so that symbol is
   trivial and there is no residual marker.
3. If \(S'\) has positive valuation, then
   \(D'\equiv\delta V'^2\) is a unit. The symbol is
   \(\chi_P(\delta)^{v_P(S')}\) and there is no
   residual marker.
4. Otherwise all factors are units and the marker
   and symbol are trivial.

Consequently the primitive angular factor at \(P\) is
\[
 \theta_P=(D,SV)_P(\delta,S)_P\,\chi_P(\delta)^{m}.
\]
The formula includes primes ramifying in \(F/\mathbf Q\),
provided the *relative* quadratic extension is
unramified or split as above; it does not require
locally square rational determinant or two contacts.
If \(V=0\) globally, \(D\) is a square and there is
no primitive angular support; the same formulas use 1
for the omitted \((D,SV)\). The strict-Q3 calculation
below ensures \(S\ne0\).

Apply Hilbert reciprocity over the real field \(F\)
to the two symbol factors, with \(a=B\).
The infinite factors are 1, since \(D,\delta>0\).
Thus only the actual small-place symbols and the
quadratic character of the half-degree real common
ideal remain. This eliminates the need to locate or
factor any above-degree angular prime to know its
**total** character.

## 2. Exact dyadic evaluation from the harmonic coefficients

Put \(x=z^{M/4}\), again of order \(d\). Directly
keeping the denominators of valuation at least
\(v_2(M)-2\) gives
\[
 B\equiv1+2(x^{-2}-x^2)+4(x^{-3}+x^{-1}+x)\pmod8.
\]
Indeed their indices are \(iM/4\), \(1\le i\le6\),
and the constant term of \(B\) drops modulo 8.
Write that as \(1+2a+4b\), with \(\bar a=-a\).
Then
\(D\equiv1+4(b+\bar b-a^2)\pmod8\).
Over the unramified dyadic real field such a unit is
square or defines the unramified quadratic extension.
If \(d\ne5\), \(v_2(V)=2\) at every dyadic place:
after multiplying the residue of \((B-\bar B)/4\)
by \(x^3\) its numerator is \((1+x)(1+x^5)\), and
\(z-z^{-1}\) is a dyadic unit. Also \(S\) is a unit.
It follows that \((D,SV)_P=1\). For \(d=5\),
\(b+\bar b-a^2\equiv1\) in the quadratic real
residue field \(\mathbf F_4\), of absolute trace 0;
thus \(D\) is square there and the same symbol is 1.

For the second symbol, \(-\delta\) defines a split or
unramified extension at 2, so \((-\delta,S)_P=1\)
because \(S\) is a unit. Write \(z=u^2\) of odd order.
The real trace identity
\[
 (u+u^{-1})S=u^{-1}B+u\bar B
\]
gives \(S\equiv1+2a\pmod4\), because the reduction
of \((u^{-1}-u)/(u+u^{-1})\) is 1. Over an unramified
dyadic field \((-1,S)\) is the quadratic sign modulo
4 of the local norm of \(S\). The sum of its residue
trace contributions is the rational trace of
\((x+x^{-1})^2\) modulo 2. Frobenius preserves that
trace, and the trace of \(x+x^{-1}\) is the Ramanujan
sum \(\mu(d)\), since every inverse pair contributes
its two primitive roots. Hence the complete dyadic
factor is exactly \((-1)^{\mu(d)}\).

## 3. Mixed conductors: a scalar real-index formula

When \(d\) has at least two distinct prime divisors,
\(N_{F/\mathbf Q}(\delta)=\Phi_d(1)=1\), so \(\delta\) is
a global unit. No extra odd exceptional places are
needed, even if \(F/\mathbf Q\) ramifies. Replacing
\(\mathfrak b_B\) by \(\mathfrak b_A\) has no effect
on the aggregate character, because the character
of a rational ideal \((\lambda)\) is the product of
the rational characters of \(N(\delta)=1\). Thus
\[
 \Theta_d=(-1)^{\mu(d)}\left(\frac{\delta}{\mathfrak b_A}\right)_{\rm odd}.
\]

In fact this uses only \(T=N_{F/\mathbf Q}(\mathfrak b_A)\),
which is odd at Q3. For any two distinct prime-power
divisors \(q^e,r^j\) of \(d\), write \(T=q^a T_0\).
Then
\[
 \boxed{\displaystyle
 \Theta_d=(-1)^{\mu(d)}\chi_4(T)\,
 \operatorname{sgn}_{q^e}(T_0)\,
 \operatorname{sgn}_{r^j}(q^a) .}
\]
Here \(\chi_4(u)=(-1)^{(u-1)/2}\) for odd \(u\), and
\(\operatorname{sgn}_h\) reads the residue \(+1\) or
\(-1\) modulo \(h\); both residues are necessarily
signs. Indeed \(\chi_P(\delta)=\chi_P(-1)\) times
the relative Frobenius sign for \(K/F\). Away from
\(q\) that sign is read from \(p^{f_P}\bmod q^e\),
using its action on the tame \(q^e\)-th roots; at
\(p=q\) read the action on the \(r^j\)-th roots.
This is valid even for rational primes ramifying in
\(K/\mathbf Q\), because relative inversion is not in
the inertia group: it is nontrivial on the prime-to-\(p\)
roots. The \(\chi_P(-1)\) product is \(\chi_4(T)\).
Thus no factorization of the real index is needed.

In particular, at **every squarefree mixed conductor
whose real inverse-common index is 1**, an actual odd
primitive angular place with negative marker is
forced. This is not yet a claim that its odd
valuation survives projection to \(\mathbf Q\).

## 4. A prime-power conductor, including deep ramified contacts

Let \(d=q^k\). At the unique place of \(F\) over
\(q\), \(\delta\) is a uniformizer and
\(N_{F/\mathbf Q}(\delta)=q\). Let \(m_A\) be the
real ideal depth, and let \(c_A\) be the residue of
\(S_A/\delta^{m_A}\) if this is a unit, or of
\(V_A/\delta^{m_A}\) otherwise. This is the same
pivot distinction as the one possible ramified
residual prime in #791.

For \(a=B\), at real depth \(m_B\), if \(S'\) is a
unit the primitive norm is a square unit. Otherwise
\(V'\) is a unit and the norm has squareclass
\(\delta\), by \(D'=S'^2-\delta S'V'+\delta V'^2\).
The two local Hilbert factors therefore collapse in
both cases to \(\chi_q(c_B)\chi_q(-1)^{m_B}\).
There is no bound on the ramified valuation.

For clarity about changing normalization, put
\(a_0=v_q(\lambda)\), \(e=[F:\mathbf Q]\), and
\(\lambda'=\lambda/q^{a_0}\). Since \(z^M\) is a
ramified residue-one unit, it does not change the
chosen leading pivot residue after removing the
common depth: use \(2a=S+(z-z^{-1})V\), with the
second summand of odd valuation. The scale
\(\lambda/\delta^{a_0e}\) has residue character
\(\chi_q(\lambda')\chi_q(-1)^{a_0(e+1)}\);
the last sign follows from the Eisenstein equation
of \(\delta\), whose constant is \((-1)^e q\).
Together with \(m_B=m_A-a_0e\), the omitted-prime
factor is \(\chi_q(c_A)\chi_q(-1)^{m_A+a_0}\chi_q(\lambda')\).
Replacing the fractional common ideal by the
integral one contributes \((q/\lambda')\); quadratic
reciprocity cancels \(\chi_q(\lambda')\).
Write \(T_0=T/q^{m_A}\). The result is
\[
 \boxed{\displaystyle
 \Theta_d=(-1)^{\mu(d)}\chi_q(c_A)\,
    \chi_4(\lambda)^{(q-1)/2}\,\chi_4(T)\,
    \operatorname{sgn}_{q^k}(T_0).}
\]
At prime-square degree the actual degree-prime
weight is a unit, but this formula does not assume
it. Multiplying the two prime-square formulas
reproduces the known global odd sign constraint
rather than an independent contradiction.

## 5. Actual Q3 cases and exact surviving valuation

For the actual conductors
\((n,d)=(441,21),(3249,57),(13225,115),(25281,159)\),
the real index is **exactly 1** by the real
lattice or the sufficient unit-resultant test.
Each is squarefree, so all four \(\Theta_d=-1\).
The complete through-degree screen gives either no
odd contact, or only split contacts with positive
angular markers: \(p=43\) for \((441,21)\), and
two at \(p=461\) for \((13225,115)\).
Thus in all four cases an actual above-degree odd
primitive depth has a negative marker. This statement
alone is not rational noncancellation for the three
larger cases.

The prime-power formula also gives above-degree
negative markers at \((441,9)\) and \((13225,25)\).
The former has index 1 and no odd through-degree
contact. The latter has real index \(5^{10}\) at the
ramified place, and its only nonramified through-degree
contact is \(p=1951\), root 144, depth one and
**positive** marker. This is a distinct nonunit
ramified test from the mixed-conductor calculation.

At both \((441,21)\) and \((441,9)\), separate exact
certificates *do* give rational noncancellation.
The cleared norms have 7621 and 3810 bits respectively.
The former has valuation exactly one at 43. Both
scalar first-jet gcds are 1, so each has at most
one geometric contact at every unramified prime.
The high parts \(W_{21}/43\) and \(W_9\) each have
gcd 1 with every other nontrivial conductor norm.
A complete prime sieve through \(10^7\) finds only
\(p=2328691\) in \(W_{21}/43\), with depth one, root
179397 and **positive** angular character; it finds
no prime at all in \(W_9\). Therefore each of the
two forced negative angular primes is strictly above
\(10^7\) and has odd **full rational discriminant**
valuation. They are distinct by the cross gcds,
and neither value is identified. The explicit
positive-marker prime is a third distinct private
odd witness. This is high-support information
at a previously proved nonsquare degree, not new
degree coverage.

Conversely an actual negative *primitive* marker alone
need not survive. Independently replay the previously
reported constant-one degree \(1315485^2\) at \(p=811\)
(#782). The two primitive contacts have orders 135 and
405, depths one, and real-pivot characters +1 and -1;
neither inverse is a contact. The complete scalar
normalized unit in this replay is 558, square mod 811,
and the total valuation is even. This is a genuine
cross-conductor cancellation of a marked angular
prime, not a counterexample to the conjecture.
The other actual ledgers replayed in the checker use
the two shared-odd places of #758 and the same-packet
two-contact case of #467. The method must control
the actual contact incidence as well as the scalar
real-index characters; it cannot infer rational
noncancellation just from a negative angular product.

## Verification and next step

Run `python3 Yamamura/Research/check_real_angular_reciprocity.py`
and optionally the same command with `--private-441`
and `--angular-obstructions`.
Exact Python 3.12.16/SymPy 1.14.0/python-flint 0.9.0:
3,360 tame Hilbert comparisons, 220 scalar Frobenius
models including ramified rational primes, 32 actual
mod-eight calculations, five simple and nine full
ramified swaps (including an actual nonunit and a
derivative-preserving odd-residual shift), and the
actual lattice and lower-prime screens above. Lean
checks the polynomial pivot and dyadic identities;
Hilbert reciprocity and cyclotomic field facts are
the written argument.

For arbitrary prescribed Q3 degrees the open
obligations are to control the actual real index
characters and to prevent different residual
odd places at the same rational prime from
canceling, in one packet or between conductors.
A product of negative primitive angular markers
does not by itself prove either of those.
