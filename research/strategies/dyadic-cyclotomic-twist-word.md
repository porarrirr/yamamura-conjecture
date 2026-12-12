# Separate cyclotomic-unit reciprocity words in the two packets

[Scope #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7653393916).
This supplies a vector of necessary collision equations in each packet
of an actual strict-Q3 prime-square degree. The odd local bits need
only the **parity of valuations**, not any angular digit of the
harmonic value. It adds to, but does not prove incompatibility with,
the two trace signs of [#693](https://github.com/porarrirr/yamamura-conjecture/pull/693).
It is different from the harmonic-value self and mixed bilinear words
of [#706](https://github.com/porarrirr/yamamura-conjecture/pull/706)
and [#708](https://github.com/porarrirr/yamamura-conjecture/pull/708).

Let \(n=q^2\), where \(q\) is odd prime and \(n\) is strict Q3.
Let \(A=L_n F_n\), \(W=\operatorname{Res}((X^n-1)/(X-1),A)\ne0\),
and define the rational cyclotomic unit
\[
 U_a(z)=\frac{1-z^a}{1-z},\qquad (a,q)=1.
\]
In either conductor \(d=q,q^2\) take \(z=\zeta_d\) and \(K_d=\mathbb Q(z)\).
If \(C\) is the complete set of tame rational primes with at least two
geometric contacts among **both** packets, a square \(W\) forces, for
each conductor and each \(a\),
\[
 \prod_{p\in C}\ \prod_{\mathfrak p\mid p \text{ in }K_d}
   \left(\frac{\overline{U_a(z)}}{\mathfrak p}\right)^{v_{\mathfrak p}(A(z))}
 =+1. \tag{*}
\]
In particular if all collision determinants are locally square and any
one of these products is negative, some odd prime outside the collision
set has odd rational valuation of \(W\). That last implication only
uses the parity obstruction, not the two old signs.

## Exact dyadic cancellation, packet by packet

The quotient \(U_a\) is an algebraic unit: numerator and denominator
generate the same ideal as their quotient is integral and they have
the same norm (use conjugacy). At an odd unramified place the local
Hilbert symbol \((A(z),U_a(z))\) gives exactly the bit in (*).
At the ramified place above \(q\), \(A(z)\) is a unit:
\(q^2F_n(X)\) modulo \(q\) has just the term \(X^n\), and
\(L_n/q^2\) is a \(q\)-unit. Both units have trivial odd Hilbert
symbol. There are no real places.

At 2, all factors are unramified and \(z\) is Teichmüller.
For units \(V_1,V_2\), write uniquely \(V_i=[\bar V_i](1+2v_i)\)
using Teichmüller units. The Hilbert symbol is
\[
   (V_1,V_2)_2=(-1)^{\operatorname{Tr}_{k/\mathbb F_2}(\bar v_1\bar v_2)}.
\]
For completeness, \(1+4c\) defines a split or unramified quadratic
extension by the Artin–Schreier polynomial; it pairs trivially with
units. If \(\bar v_1=u\ne0\), the ramified quadratic extension
defined by \(1+2v_1\) has uniformizer \(1-\sqrt{1+2v_1}\) (its
quadratic equation is Eisenstein). The norm of \(a+b(1-\sqrt{1+2v_1})\)
is congruent to \(a^2+2ab-2v_1 b^2\bmod4\).
For norm residue 1 we have \(\bar a=1\), so the possible second
digits are \(b+ub^2\) in \(k\); after multiplying by \(u\) these
are the trace-zero Artin–Schreier image. The modulo-4 constraint
suffices since \(1+4c\) already pairs trivially with units.
If \(u=0\) use the unramified case. This proves the formula.

Let \(M\) be the largest power of 2 below \(n\) and
\(\lambda=L_n/M\). At strict Q3,
\[
 A(X)\equiv\lambda\left(X^M+2X^{M/2}+2X^{3M/2}\right)\pmod4 .
\]
Thus its normalized second digit at \(z\) is
\((\lambda-1)/2+\bar z^{M/2}+\bar z^{-M/2}\); it is invariant
under inversion of \(z\). Also \(U_a(z^{-1})=z^{1-a}U_a(z)\),
so its normalized second digit is invariant because the multiplier
is Teichmüller. Sum the traces over all dyadic places in \(K_d\).
The sum is a sum over **all** roots of order \(d\) in the algebraic
closure of \(\mathbb F_2\), with distinct inverse pairs, and is
zero. Consequently the *product* at 2 is \(+1\) on each conductor
separately, without assuming \(W\) square.
This proof still holds when adding a constant to \(A\) divisible
by 4, provided the \(q\)-unit condition is preserved.

Hilbert reciprocity now gives product \(+1\) over all odd tame places
of each conductor. Outside \(C\), either there are no contacts, or
one geometric contact, necessarily split and unique in both packets.
If \(W\) is square that contact has even depth. This proves (*)
and the independent-witness implication.

## Primitive projection at \(7307^2\), \(p=102299\)

For \(q\equiv3\bmod4\), use a generator \(g\) of the square subgroup
of \((\mathbb Z/q)^\times\) of odd order \(m=(q-1)/2\).
The rows below use \(a=g^j\), lifted arbitrarily to integers; we
only use the conductor-\(q\) packet. Regard the row of bits as a
polynomial in \(\mathbb F_2[X]/(X^m-1)\).

* An even residue-degree place contributes zero. Indeed in cyclic
  \((\mathbb Z/q)^\times\) its Frobenius subgroup contains \(-1\).
  The unit \(z^{(1-a)/2}U_a(z)\), with exponents read modulo \(q\),
  is invariant under inversion and lies in the index-two subfield
  of the residue field. It is a square in the residue field,
  and the correcting power of \(z\) is also square.
* For odd \(f>1\), Frobenius \(p=g^\ell\bmod q\).
  The identity \(U_{ap}(z)=U_a(z^p)U_p(z)\) and
  \(\overline{U_p(z)}=(1-\bar z)^{p-1}\) show that the bit is
  invariant under shifting \(j\) by \(\ell\).
  The projective row modulo \(\Phi_m\) is zero:
  \(X^\ell-1\) is a unit there since \(m\) is odd and
  \(0<\ell<m\). The corresponding ring cancellation is Lean-checked.
* A split contact \(z^{\pm g^k}\) contributes the row
  \(c(j+k)+c(k)\) where \(c(j)\) is the character bit of
  \(1-z^{g^j}\); inversion does not change the ratio bit,
  since the inversion multiplier has odd order.

At the actual \(q=7307,p=102299\), there are two split contacts
\(82597,64415\) of depth one, both lower. The two roots lie
in reciprocal-pair coordinates \(0,3235\) with \(g=4\).
The literal 3653 coefficients of \(c\) have
\(\gcd(c,X^{3653}-1)=1\) and the actual twist-ratio row has
gcd \(X+1\) with \(X^{3653}-1\). Thus the cyclic span of this
tame row has dimension 3652; its projection generates the
whole primitive component of dimension 3360. In particular
the row's primitive component is nonzero and cannot be
countered by any collection of nonsplit lower places.
Under a square \(W\), the companion required by (*) includes
at least one **other fully split lower place** with a nonzero
primitive row. This does not guarantee that this companion
is isolated, and does not use any upper angular units.

The degree-25 shift of [#695](https://github.com/porarrirr/yamamura-conjecture/pull/695)
has both older signs and complete collision set \(\{31\}\)
with square determinant there. Both depth-one contacts
are lower, \(2,4\bmod31\). The unit \(U_2=1+z\) gives
\(\left(\frac{(1+2)(1+4)}{31}\right)=-1\). The shift is
divisible by 8 and 5, so dyadic cancellation and the ramified
unit argument both still apply. Thus the new word detects the
separate odd valuation that the two signs did not detect.
The shift is a separation experiment, not an original-degree
counterexample to the all-site target.

Replay with `python3 Yamamura/Research/check_dyadic_cyclotomic_twist_word.py`
(python-flint). It verifies the actual contact gcd, exact two
depth digits, explicit vector, ranks and a row of the prior
shift. Lean checks algebraic Artin–Schreier and primitive
cancellation kernels; the number-field proof is above.
Remaining: exclude matching of primitive rows among the
unknown split collision primes, or isolate one forced contributor.

## Absolute packet values, not just ratios

Replacing \(U_a\) by \(V_a(z)=1-z^a\) yields a prescribed
**absolute** word in each packet. Although \(V_a\) has a
ramified divisor, both exceptional contributions are explicit.
Put \(m=(q-1)/2\), \(\lambda_2=L_n/M\), and
\(\lambda_q=L_n/q^2\). If \(W\) is a square, then, for every
\((a,q)=1\), the collision products made with \(V_a\) are
\[
 \begin{array}{rl}
 d=q: &-\;(-1)^{m(\lambda_2-1)/2}
                    \left(\dfrac{\lambda_q}{q}\right),\\
 d=q^2: &\phantom{-}(-1)^{m(\lambda_2-1)/2}
                    \left(\dfrac{\lambda_q}{q}\right).
 \end{array}
\]
The signs are opposite even though the twist ratio word is
trivial in each packet.

Indeed \(V_a\) has valuation one at the unique prime above \(q\)
(\(a\) prime to \(q\)) and is a unit at every other finite place.
The residue of \(A\) at that ramified prime is \(\lambda_q\),
so the ramified Hilbert symbol is the Legendre symbol
\((\lambda_q/q)\), in both packets.
At 2 the normalized second digit of \(V_a\) changes by \(1\)
under inversion, because \(V_a(z^{-1})=-z^{-a}V_a(z)\).
Thus the exponent summed over a reciprocal pair is just the
normalized second digit of \(A\). Summing these digits over
pairs gives \( (\varphi(d)/2)(\lambda_2-1)/2+
\sum_{z\text{ primitive of order }d}z^{M/2}\) in characteristic 2.
The power permutes the primitive roots and their sum is \(1\) for
\(d=q\) and \(0\) for \(d=q^2\), immediately from the coefficient
of degree \(\varphi(d)-1\) in the two cyclotomic polynomials.
Finally \(\varphi(d)/2\) has parity \(m\) in both cases, and
Hilbert reciprocity gives the claimed absolute words, with
noncollision symbols discarded as before. No new assumptions
on the angular units at the collision primes are needed.

Consequently, if at every collision prime one of these two
packets has even depths everywhere, then that packet is forced
to be the one with prescribed \(+\) sign, and the other must
supply a nonzero cyclotomic character. If both packets have
only even depths at all collision sites, an independent odd
rational valuation is forced. This is a constraint on where
the two-packet odd depth can occur, not a proof that such
depths cannot match. The absolute formulas above are written
number-field arguments, not additional Lean declarations.
