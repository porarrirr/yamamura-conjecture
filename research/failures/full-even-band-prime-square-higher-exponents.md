# Whole even bands at higher exponents do not witness unramified prime squares

Scope: #1, following the active-orbit resultant method in #435.
This is an obstruction to an auxiliary strategy, not to Yamamura's
conjecture or to the use of proper factors of a band polynomial.

Let (B_m = msum_{j=0}^{m-1} X^j/(j+1)) over (mathbb F_p), with
(0<m<p) and (m) even. Let (G_n=(X^n-1)/(X-1)).
For an unramified square (n=s^2>0), if the **whole** (B_m) divides
(G_n), then (gcd(s,p-1)>1).

For (m<p-1), monicity and the divisibility by (X^n-1) imply that
((-m)^n=1) using the resultant of (B_m) and (X^n): the same
resultant with (1) is one. Here the sign is negative because the
degree (m-1) is odd. The nonidentity element (-m) therefore has
order dividing both (s^2) and (p-1). The last band is excluded
separately: pairing denominators (j) and (p-j) gives (B_{p-1}(1)=0),
while (G_n(1)=n
e0) modulo (p).

In particular, if (s=q) is prime, (p
mid q), and (p^ele q^2),
the whole even band can only be active at (e=1): for (ege2)
we have (ple q) and (gcd(q,p-1)=1). This includes every
third-dyadic-quartile prime square and does not rely on dyadic scale.
The exponent restriction is necessary: (q=5,p=11,m=2) has
(B_2=X+2), and (-2) has order 5 mod 11, so (B_2mid G_{25}).

The Lean module is `Yamamura/Research/PrimeSquareNormBarrier.lean`.
The only copied source is the unchanged `BandResultantCompression.lean`
(blob `531f5d5269297903d7335b185c27612a94176405`, also used by #435).
Reproduce with `python3 scripts/verify.py` on Lean/Mathlib 4.36.0.
