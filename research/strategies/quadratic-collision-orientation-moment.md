# An orientation moment supported only on rational nonsquare places

Exploration for [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1),
[scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7657508571).
Uses the mixed/self pairings of #706/#708 and the absolute pushdown of
#834, whose two projections agree at **every** locally square site.
Their difference forces another rational nonsquare witness without
an upper bound on the number of locally square colliders. It does not
assert that some difference is nonzero at every degree.

## The mixed/self jet

Let \(q\equiv1\bmod4\) be prime and \(n=q^{2a}\) be strict Q3.
Put \(A=L_nF_n\), let \(K=\mathbb Q(\zeta_q)\), and in \(K\) set
\(L=A(\zeta_q)\) and
\(R=\prod_{j=2}^{2a}N_{K_{q^j}/K}(A(\zeta_{q^j}))\).
The rational norm \(W=N_{K/\mathbb Q}(LR)\) has the discriminant
squareclass. Index translates by \(G=(\mathbb Z/q)^\times\), cyclic
of order \(m=q-1\). Use \(t=T+1\) in \(\mathbb F_2[T]/(T^m-1)\)
and \(J:T\mapsto T^{-1}\); \(J\) sends \(t\) to \(t+t^2\bmod t^3\).
Taylor coefficients through \(t^2\) are independent of representatives
since \(4\mid m\).

At an odd \(p\ne q\), let \(f=\operatorname{ord}_q(p)\) and first
encode the distinct places of \(K\) in the cyclic quotient of order
\(h=m/f\). Write \(E,F\) for the depth-parity words of \(L,R\),
and \(U,V\) for their normalized unit character words. Write
\(e=\operatorname{bit}_{\mathbb F_{p^f}}(-1)\). The standard tame
quadratic Hilbert pairing of translates gives the mixed word
\[
 X=eEJF+EJV+UJF
\]
and the two self words
\[
 Y_L=eEJE+EJU+UJE,\qquad
 Y_R=eFJF+FJV+VJF .
\]
The convention for the mixed shift may invert the entire word, which
does not affect its first Taylor coefficient. Inflate each pairing
word (not each factor separately) by periodic repetition to the full
group. The global sums of the three pairing words over odd \(p\ne q\)
are zero by Hilbert reciprocity. At \(q\) the values are units, since
the \(q\)-normalized harmonic reduction is a monomial; the infinite
places are complex. At the primes above 2, each critical value,
after removing a square, has principal divided digit
\(\epsilon+z^{M/2}+z^{-M/2}\bmod2\), where \(M\) is the largest
dyadic power at most \(n\). Such digits are invariant under inversion
and remain so after relative norms (the digits add over the roots
in a fibre). The dyadic Hilbert trace summed over the places is the
sum over geometric conjugates, whose inverse pairs cancel. This is
the #706 dyadic argument applied directly after the norms, consistent
with #708's projection formula.

For even \(f\), the repetition polynomial
\(\sum_{i=0}^{f-1}T^{ih}\) has \(t\)-order
\(2^{v_2(m)}-2^{v_2(h)}\ge2\). Thus the mixed first coefficient is
zero. The two self words have augmentation zero on the quotient
because \(e=0\) and the other two terms have the same augmentation.
Their inflated second coefficients are therefore also zero even
when the repetition polynomial has \(t\)-order exactly two.
For odd \(f\), \(4\mid h\) and repetition is 1 through degree two.

At odd \(f\), the sum of the mixed first coefficient and the two
self second coefficients is the explicit local bit
\[
 \Phi_p=(\delta_p(1+d_p)+u_p)b_p+d_p v_p .
\]
Here \(d_p=E(1)+F(1)\) is rational valuation parity, and
\(u_p=U(1)+V(1)\) is the rational divided-unit character. The
quantities \(b_p=[t](E+F)\), \(v_p=[t](U+V)\) are the corresponding
depth and unit bits on the quadratic **nonresidue label** branch.
The residue degree is odd, so the rational norm preserves these
depth parities and unit characters. Finally \(\delta_p=e\) is the
quadratic bit of \(-1\bmod p\). To expand the formula, the second
coefficient of one self word is
\(e(E_0+1)E_1+E_0U_1+E_1U_0\), using \(E_1^2=E_1\).
Add the analogous upper term and the ordinary Leibniz expansion of
\([t]X\). By the global pairings, \(\sum_p\Phi_p=0\).

In the locally square case \(d_p=u_p=0\), this reduces to
\(\Phi_p=\delta_p b_p\). In particular an aligned mixed depth-one
pair with relative prime-order label a quadratic nonresidue has
\(\Phi_p=1\) whenever \(p\equiv3\bmod4\), regardless of its
normalized angular units. No single-site restriction is used in
the general formula.

## The absolute jet and the square-invisible difference

For odd \(f\), let \(B\) encode the absolute base character word
\(a\mapsto \operatorname{bit}_{\mathbb F_{p^f}}(1-\lambda^a)\), where
\(\lambda\) is a fixed labelled generator of the order-\(q\) roots
at that place. Let \(k=2^{v_2(q-1)-1}\). Inversion shifts labels by
\(h/2\) and changes the bit by \(\delta_p\), hence in the quotient
word algebra
\[
 (1+T^{h/2}) B=\delta_p(1+T+\cdots+T^{h-1}).
\]
The first factor has \(t\)-order \(k\), and the all-one word has
order \(2k-1\), each with leading coefficient 1. Thus
\(B\equiv \delta_p t^{k-1}+K_p t^k\bmod t^{k+1}\); coefficients
lower than \(k-1\) vanish. The unknown \(K_p=[t^k]B\) is just an
explicit absolute character coefficient. The local pushdown word
of #834 is the convolution of this base word with the reversed
parity word \(E+F\). The reason there is no additional multiplicity
in \(F\) is that each relative residue degree above \(K\) is a power
of \(q\), hence odd. Inflating the word for odd \(f\) does not change
the required Taylor coefficient (the step \(h\) is a multiple of
\(2k\)). Its coefficient is
\[
 \Theta_p=\delta_p b_p+d_p K_p.
\]
In the even \(f\) case, inversion is a Frobenius power, and the
absolute base word is constant: if \(Q=p^{f/2}\), the expression
\((1-\lambda^a)^{Q-1}=-\lambda^{-a}\) shows that the quadratic sign
in \(\mathbb F_{Q^2}\) is independent of \(a\), using the odd order
\(q\mid Q+1\). The full constant word has \(t\)-order \(2k-1>k\),
so this case contributes zero.

Now the unconditional absolute sum of #834 is a constant word,
which has vanishing \(t^k\) coefficient. Thus
\(\sum_p\Theta_p=0\). This also shows that the square-case
orientation parity \(\sum_p\delta_pb_p=0\) follows already from
the absolute identity at its **2-primary** Taylor coefficient,
not from a primitive odd-character projection. Subtract the
two identities (addition in characteristic two):
\[
 \boxed{\quad\sum_p\Psi_p=0,\qquad
 \Psi_p=(u_p+\delta_p d_p)b_p+d_p(v_p+K_p)\quad}
\]
at odd \(f\), and \(\Psi_p=0\) at even \(f\) and at \(2,q\).
It is zero whenever \(W\) is locally square. This does not
give the converse. Relabelling by a nonresidue exchanges the
two branch bits, changing \(b_p,v_p,K_p\) by \(d_p,u_p,\delta_p\)
respectively; the displayed bit is unchanged.

If an exact finite set of places has odd \(\Psi\)-sum, a **different
rational nonsquare place of odd \(f\)** exists. All locally square
collision profiles are ignored by \(\Psi\), even if there are many
and the individual two absolute and mixed jets are nonzero.
When the residual has zero valuation parity, it is an angular
nonsquare with odd depth in both quadratic branches, not an
odd rational valuation. This distinction is essential.

## Actual degree \(n=5^{46298}\)

This is strict Q3. At 1051 (mod 4 = 3), the two leading base-prime
digits are 371,360 and normalization exponent is 10709.
The full nonidentity stationary gcd has just \(671\) of order 5
and \(254\) of order 25. The latter pushes down to
\(254^5=671^3=710\bmod1051\), so the alignment power 3 is a
nonresidue modulo 5. The divided digits are 718,953, the regular
norm is 61, and the full unit is \(80\bmod1051\), square.
Thus the two individual orientation jets both give one and
their difference is zero.

At \(p=241\) there is one contact (root 91); the two quadratic
branch depths are \(1,0\), with unit residues \(59,174\).
Here \(\Phi_{241}=0,\Theta_{241}=1,\Psi_{241}=1\).
The exact 306-prime census through 10000 over \(p=1\bmod5\)
finds nonempty stationary profiles only at 11,101,241,251,401,1051.
For the other five nonempty profiles \(\Psi=0\); odd primes in
other residue classes have even \(f\) and contribute zero.
Hence there is another genuine rational nonsquare witness at
some \(p>10000,\ p\equiv1\bmod5\). Its value is not identified.
In particular, the square-local mixed pair at 1051 cannot
discharge this residual.

Census details: if \(5^r\) exactly divides \(p-1\), a primitive
\(5^j\)-th root above level \(r\) has orbit degree \(5^{j-r}\)
by lifting the exponent. Thus the degree-\(b\) leading harmonic
polynomial can only meet roots of order dividing
\(5^r5^{\lfloor\log_5 b\rfloor}\). A single exact gcd in this
bound is sufficient, regardless of the size of \(n\); for
1051 it is the gcd with \(X^{3125}-1\). Depth-one digits use the
top two denominator shells. At the small split contacts the
branch regular products are resultants against the products of
\((X^{5^{j-1}}-\lambda^i)\) with \(i\) in the chosen quadratic
label class; remove the contact factors before taking the unit.
At 1051 an independent full norm uses the factorization of the
leading harmonic with the two contacts removed, reduction of
\(X^n-1\) at each factor and exact derivative factors.

### The whole certified pattern recurs in infinitely many Q3 degrees

The same complete low-census pattern, including the square-local
mixed pair and residual above 10000, holds at infinitely many even
powers of 5. To see this without assuming simultaneous
equidistribution, first keep the leading digits through the second
shell at the six contact primes and the first shell at each other
checked prime. The leading gcds and divided digits then remain
unchanged. In the branch resultant at a contact prime, for each
factor of the leading harmonic polynomial over the residue field
write \(\alpha\) for a root. The sequence
\(\alpha,\alpha^5,\alpha^{25},\ldots\) is eventually periodic:
its \(5\)-primary order disappears after at most
\(v_5(p-1)+v_5(\deg f)\) steps, and raising to 5 thereafter
permutes the prime-to-5 part. The case \(\alpha=0\) is constant.
The grouped branch evaluation multiplies the nonzero factors at
each step; after one eventual period a fixed nonzero residual
factor is accumulated, so the product is itself eventually
periodic in the number of steps. For an actual contact, the unique
vanishing factor is replaced by its derivative at that fixed
early step. Leading scalar powers are periodic once their
\(5\)-primary modulus is saturated as well. All those thresholds
are below the anchored exponent 46298 (the leading polynomials
at the six contact primes have degree at most 371). In particular
the two branch units and the full unit at 1051 can be kept fixed
by one positive even period in the exponent.

On that arithmetic progression, simultaneously return the phases
of the exponent times \(\log_p 5\) for the 306 checked primes and
times \(\log_2 5\) close to their anchor phases. Recurrence of a
torus rotation to the identity, or simultaneous Dirichlet
approximation, gives infinitely many such returns. The digit and
strict-Q3 conditions are open at this anchor: there is no exact
base-\(p\) boundary since \(p\ne5\) and the denominator-shell
powers here exceed one, and no dyadic boundary at an odd power
of 5. Each return therefore preserves the relevant data and
forces a second rational nonsquare at some \(p>10000\) in the
same residue class. This is an infinite family, not a covering
argument for all even exponents.

Replay with Python 3.12.16, python-flint 0.9.0 and SymPy 1.14.0:

    python3 Yamamura/Research/check_quadratic_orientation_moment.py
    python3 scripts/verify.py

Lean 4.36 checks the quadratic bit identities. The Hilbert
and orbit arguments and the coefficient extraction are written
proofs. **First unresolved:** force a nonzero actual difference
or an independently certified rational nonsquare at *every*
strict-Q3 odd square, and handle the ramified correction for
composite roots. A zero difference at every place is not the
assertion that the discriminant is square.
