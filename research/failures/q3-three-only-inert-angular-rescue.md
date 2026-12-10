# The remaining 3-only inert sector also fails angular rescue

Refs #1, #396/#493/#496/#498 and the [Klein inversion filters](../strategies/klein-inversion-filters.md).
At the actual odd prime p=701≡8 mod 63, consider the short log
H=∑_(j=1)^28 X^(j−1)/j over F_p. The full nonidentity stationary gcd
for each degree below is exactly the single irreducible orbit
S=X²+237X+550, of order 189=27·7. The Frobenius fixes the seventh
root and inverts the order-27 part, so this is the **3-only** sector,
not one of the two sectors already studied in #496 and #498.

| a,b in n=3^(2a)7^(2b) | leading exponent e | next digit r | stationary first digit coefficients | complement | stationary norm | rational unit | class |
| --- | ---: | ---: | --- | ---: | ---: | ---: | --- |
| 3,181 | 108 | 159 | (246,265) | 300 | 292 | 676 | square |
| 23,99 | 66 | 570 | (464,523) | 567 | 411 | 305 | nonsquare |

Both degrees satisfy the strict Q3 inequalities. Here e=floor(log_p n)
and r=floor(n/p^(e−1))−28p. The nonzero first digits give depth one in
the only degree-two orbit, so the rational valuation is even. Its
angular unit is nevertheless square in the first case. Therefore
none of the three separate even Frobenius sectors admits a universal
below-degree angular rescue. This does not concern fully split or
above-degree-only assertions and is not a counterexample to Yamamura.

## Independent short replay

Modulo p², let z be the unramified lift, obtained by raising the class
of X modulo S to p² (killing the p-primary unit part), with order 189.
With w=z^(p^(e−1)), sum the surviving terms directly for
1≤k≤28p+r: the coefficient of w^k is (k/p)^−1 modulo p² if p|k,
and p k^−1 otherwise. This is p^e F_n(z) mod p², because lower
denominator layers vanish. There is no degree-n polynomial calculation.

For the complementary product normalize H to monic and write H=S H0.
Let G=(X^n−1)/(X−1). The quotient G/S is computed modulo H0 from
the remainder of X^n−1 modulo (X−1)H0, then divide by X−1 and invert S.
At a root of S it is G'/S'=n/(X(X−1)S'). The product of the two
resultants, of H0 and S against the respective reductions of G/S,
is the normalized complementary product over the nonsingular
critical roots, up to squares. The leading H coefficient is raised
to the even degree n−3, and the extra root monomial has odd order.
The formula is unchanged by the Frobenius permutation coming from
the leading p^e power. The p-clearing power p^(e(n−1)), the
discriminant sign and n itself are all squares for these odd square
degrees. Multiplying by the quadratic norm of the stationary first
digit therefore gives the angular class stated above.

The same two signs occur infinitely often in their respective phase
windows. Fix a at each seed and preserve n modulo p and the order of X
in the unit groups of the finitely many polynomial quotients used
above. The total modulus has v_7≤2: in the quotient with possible
nilpotents their kernel is a p-group, the residue factor degrees are
≤28, and for those f, v_7(p^f−1)=1+v_7(f)≤2. Since the seed values of b
far exceed this, an arithmetic progression of increasing b preserves
all those congruences. Simultaneous homogeneous recurrence of the
binary and base-701 logarithmic phases preserves the two strict windows
(m=28 and the stated r), with no independence assumption. Parity of e
only changes the stationary digit by Frobenius, so its norm is unchanged.

Reproduce with python-flint 0.9.0, SymPy 1.14:
`python3 Yamamura/Research/check_q3_three_only_inert.py`.
Lean checks the final norm products and Legendre signs; the modular
resultants, harmonic lifts, and recurrence are separately verified as
described above.
