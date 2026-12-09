# An actual oriented-inert mark can be rationally square

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7568770791)),
#376/#387/#396/#465/#493 and
[the conductor-63 oriented cut](../strategies/full-dyadic-character-spectrum.md).
This is a refutation of an **auxiliary local rescue claim**, not
of the Yamamura conjecture or the marked-prime existence theorem.

## Exact claim that fails

For the real-silent Q3 family \(n=3^{2a}7^{2b}\), \(a\ge2\),
consider a prime marked by the oriented degree-six norm and
the explicit \(\xi/\sigma\xi\) reciprocity probe of the linked
strategy. The claim that a marked prime must make the rational
discriminant locally nonsquare is **false**, even when it has
only one actual critical orbit, of depth one.

In both controls below \(p=503\equiv-1\bmod63\). It splits in
the real cubic field, and is inert in the imaginary quadratic
step. The unique singular critical orbit has polynomial
\(S=X^2+12X+1\bmod503\); its residue degree is two and its
exact root order is 63. At one root, the period values
\(\eta,\sigma\eta\) are \(329,302\) respectively, and the two
values of \(b_2=435+411\eta+80\eta^2\) are \(482,118\).
Their quotient is nonsquare in \(\mathbb F_{503}\).
Because the local step from the cubic to the oriented field
is the unramified quadratic step, its residue symbol on
\(\xi/\sigma\xi\) equals the symbol of \(b_2/\sigma b_2\).
There is exactly one odd oriented label of depth one, so this
is a genuine marked column of the **actual** harmonic values.

\[
\begin{array}{c|c|r|r|r|r|r}
 a&b&e&r& \text{complement}&
   \text{normalized value modulo }S&\text{quadratic norm}\\ \hline
140&68&91&364&286&248+339X&26\\
74&166&129&155&247&224+128X&152
\end{array}
\]
Here \(m=\lfloor n/p^e\rfloor=483\) and
\(r=\lfloor n/p^{e-1}\rfloor-483p\). Each \(n\) is in Q3
(checked with exact integer inequalities). Both normalized
values are nonzero. The rational discriminant valuation is
even (the normalized product has valuation two). In the
first row both unit characters are positive; in the second
both are negative. In either case their product is positive,
so the actual rational discriminant is a square in
\(\mathbb Q_{503}\).

## Independent exact verification

With \(H=\sum_{j=1}^{483}X^{j-1}/j\) in characteristic 503
and \(G_n=(X^n-1)/(X-1)\), modular powering gives
\(\gcd(H,G_n)=S\). In either row \(H/S\) is coprime to \(S\).
The nonsingular product can be computed without constructing
a degree-\(n\) polynomial: after normalizing \(H\) to monic,
compute \(G_n/S\) modulo \(H/S\) by a binary geometric sum
and the inverse of \(S\); on \(S\) use
\(G_n'/S'= n/(X(X-1)S')\). The product of the two small
resultants gives the displayed complement. The actual
reduction of \(p^eF_n\) on nonsingular roots is
\(X^{p^e}H(X^{p^e})\); Frobenius permutes their residues,
and the monomial product has odd order, hence is square.
The omitted leading-coefficient power is also square
because the number of nonsingular roots is even.

In the unramified quadratic ring modulo \(p^2\) with
polynomial \(S\), raise its coordinate to \(p^2\) to
obtain the root-of-unity lift. Only exponents
\(k p^{e-1}\) for \(1\le k\le483p+r\) survive in
\(p^eF_n\bmod p^2\). The coefficients at \(p\nmid k\) are
\(p/k\), and at \(p\mid k\) they are \(1/(k/p)\).
Grouping exponents modulo 63 gives the exact first
normalized digit in the table. Its two conjugates contribute
the displayed norm with no unresolved deeper terms.
The rational prefactors \(n\) and \(p^{e(n-1)}\) are squares,
and the discriminant sign is positive.

Run `python3 Yamamura/Research/check_q3_oriented_inert.py`
with Python 3.12 and python-flint 0.9.0. No floating-point
calculation, integer factorization, or degree-\(n\) polynomial
enters the resulting certificate. Lean only checks the finite
Euler-symbol arithmetic.

## The failure repeats infinitely often

Fix \(a\) at either seed. Let \(T=p\,\operatorname{ord}(X)\),
with the order taken in the units of
\(\mathbb F_p[X]/((X-1)H)\). This is finite since \(H(0)=1\).
Congruence of \(n\) modulo \(T\) fixes the active gcd, the
geometric remainder, and also the derivative numerator
\(n\bmod p\). The 7-part of \(T\) is at most \(7^3\).
Indeed passage to the residue fields has a \(p\)-group
kernel; each residue-field order divides \(p^f-1\) for
\(f\le483\). Since \(p\equiv-1\bmod7\) and
\(v_7(p^2-1)=1\), the only nonzero valuations occur for
even \(f\), and then \(v_7(p^f-1)=1+v_7(f/2)\le3\).
Thus all later \(b\)'s have sufficient 7-power divisibility,
and a fixed congruence on \(b\) starting at the seed
keeps \(n\bmod T\) unchanged (use the order of 49
modulo the part of \(T\) prime to 7).

Along this progression, recurrence of the binary and
503-adic logarithmic phases gives arbitrarily large \(b\)
with the same strict Q3 window and the same \(m,r\).
The active normalized norm does not depend on the
parity of \(e-1\), since \(p^{e-1}\bmod63\) is either
\(1\) or \(-1\), and inversion is conjugation on this
quadratic residue orbit. This gives infinitely many
actual failures of rational local rescue, with no
assertion of a square discriminant over \(\mathbb Q\).

Only the **inert, below-degree** rescue assertion is
ruled out. This leaves a distinct need for a theorem
forcing a split marked prime, or a mechanism using
other primes; it does not refute rescue under stricter
above-degree hypotheses.
