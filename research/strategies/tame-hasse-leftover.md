# Tame Hasse signs from a leftover resultant and even-depth angles

Scope #1 comment 7649776173. Complements #693, #705, #754,
#759–#761. The derivation is independent of a bound on
stationary depth. It applies at primes not dividing the
degree, or to the unramified tame part in #754. It does
not force a global disagreement of the required signs.

## Exact reduction at any tame odd prime

Let n be an odd square, p an odd prime not dividing n,
G=(X^n−1)/(X−1), and A an integrally normalized harmonic
weight, for example L_n F_n. Put B=A mod p. The monic
complete contact factor is g=gcd(G,B) over F_p. Write
g=g_O g_E, where g_O contains the residue orbits of odd
positive depth and g_E those of even positive depth.
Set w=G/g, j=B/g in F_p[X]. Define

    s = deg g, r = deg w, s_O = deg g_O, s_E = deg g_E,
    V = actual cleared critical-product valuation,
    theta = V mod 2 = s_O mod 2,
    eta = quadratic character of the normalized full angular unit,
    rho = chi_p(Res(w,j)), beta = chi_p(−1),
    K_E = beta^(binom(s_E,2) + theta s_E)
           chi_p(disc(g_E) S_E).

Here S_E is the product of the norms of the first unit
digits at the even-depth contacts. The conventions for
empty products and discriminants of degree at most one
are 1. The factors at w do not contribute to S_E. The
two local trace forms with weights A and (1−X)A have
Hasse signs exactly

    (epsilon_U, epsilon_V)
       = eta^(1+theta) rho K_E · (chi_p(g(1)), chi_p(g_E(1))).

In particular, in a square local class eta=+1 and theta=0.
If every contact depth is odd, K_E=1 and the pair is
(chi_p(g(1) Res(w,j)), chi_p(Res(w,j))). No odd-depth
individual angular digits are needed once eta is known.
With mixed depths the sole contact-angle correction is
from the even-depth factors. The ratio of the two signs
is chi_p(g_O(1)). This specializes the ratio of #759 and
is consistent with the degree-prime decomposition in #754.

### Derivation

Since p∤n, the critical algebra is a product of unramified
fields. Each weighted trace term of depth d can be scaled
by a square so its power of p is p^(d mod 2).
For the first form let D_O and D_C denote the quadratic
characters of the unit determinant of the sum of the odd
blocks before that scale, and of the complementary unit
blocks. The critical algebra's discriminant is
(−1)^((n−1)(n−2)/2)n^(n−2), a rational square here.
Consequently D_O D_C=eta. The odd block's Hasse sign is
beta^binom(s_O,2) D_O^(s_O−1), with the formula interpreted
as +1 if there is no odd block. The cross determinant
factor is D_C^s_O. Equivalently including the empty case,
the full Hasse sign is beta^binom(s_O,2) D_O eta^theta.
Also D_O=chi_p(disc(g_O) S_O), where S_O is the analogous
normalized contact norm. If W_reg is the actual regular
norm residue, then eta=chi_p(W_reg S_O S_E).

The key differentiation identity at every root y of g is

    w(y) = G'(y)/g'(y) = n / [ y (y−1) g'(y) ].

All y are of odd order, so their product has trivial
quadratic character in F_p. The factor n^s has trivial
character since n is a square. The sign in swapping
Res(w,g) to Res(g,w) cancels (−1)^s from the product
of y−1 since r and s have the same parity. Multiplying
the differentiation identity and using the derivative
formula for disc(g) gives

    chi_p(W_reg)
      = beta^binom(s,2) chi_p(disc(g) g(1)) rho.

The cross resultant in disc(g_O g_E) is a square.
Combining the powers of beta leaves
binom(s_E,2)+s_O s_E, hence binom(s_E,2)+theta s_E.
This replaces W_reg and cancels D_O's discriminant factor.
Twisting by 1−X multiplies D_O by chi_p(g_O(1)); it
does not change eta because the norm of 1−X on the
complete critical algebra is G(1)=n. This proves both
displayed signs.

For p≤n with leading digit b, B is a nonzero scalar times
H_b^(p^a). Its contribution to rho can be computed with
H_b/g: the extra factor g^(p^a−1) is a square on w and
the Frobenius exponent is odd. When using the normalized
scale p^aF_n instead of L_nF_n, use all unit digits with
the same scale. Changing the common unit affects the
answer only by its character to the power theta. In the
locally square case there is no effect. The leftover
resultant uses a short remainder: compute X^n−1 modulo
j(X−1)g, then divide exactly by (X−1)g and retain the
leading coefficient correction in Res(w,j).

## Sharp first band for a negative second sign

For Band 1 and Band 2 there cannot be a tame collision
of corank at least two. At a Band-3 tame collision g
has degree two and is the full nonidentity quadratic,
and the leftover in the H_3 representation is a scalar
times X. Its resultant character is trivial: r is
even and the critical roots have odd order. Under a
local square, either no depth is odd (both signs +), or
both geometric depths are odd. In the latter case
the signs are (chi_p(11/2),+1). This holds even for
nonsplit contacts and at arbitrary depth.

This is already sharp in **Band 4**. At the actual
strict-Q3 n=1319661915²=1741507569901467225, p=331, the
entire contact polynomial is (X−321)(X−139); the
remaining nonidentity digit root is 311. Their orders
are respectively 55,165,330. The two contacts have
depth one with divided digits 6,66. Exact regular/full
normalized units are 97 and 16; the local determinant
is square. The leftover resultant residue in the H_4
normalization is 162 (a nonresidue), g(1)=137
(a nonresidue), so the actual two local signs are
**(+1,−1)**. At the different Band-2 prime 31, the
normalized unit is 11, a nonresidue. The valuation two
at 331 is that of the cleared critical product, not
the unscaled rational discriminant.

This sharpness pattern has infinite returns. Preserve
the square root modulo 3386130=lcm(331·330,31·30).
The first two 331-digits are reproduced by
floor(n/331^(a−1))=1324 with a maximal, all relevant
roots split at 331, and the finite geometric remainder
is preserved by the modulus. Keep Band 2 at 31 and
strict Q3. The three open log conditions are interior
at the explicit witness. Compact torus returns have
bounded gaps and give positive lower relative density
of qualifying square roots in the chosen progression.
No distinction between this local marked collision
and the entire global set is suppressed.

## Verification

The exact replay compares 19 full integer trace Grams,
including independent synthetic cases with mixed depth
parities and both total parity regimes. At n=25,p=31
it also uses a full actual Gram. It reproduces the
known #695/#760 signs using only the prior normalized
unit bit and the computed leftover, and independently
checks the new actual Band-4 digits, remainder, signs
and outside 31 witness. Synthetic polynomial weights
are not harmonic counterexamples.

    python3 Yamamura/Research/check_tame_hasse_leftover.py
    python3 scripts/verify.py

Lean checks the derivative evaluation, sign algebra,
and selected exact arithmetic. The local-field
diagonalization and recurrence links are written
mathematics. The missing step is a global obstruction
to the joint values of these residual signs, or an
independent full nonsquare witness for every prescribed
odd-square degree.
