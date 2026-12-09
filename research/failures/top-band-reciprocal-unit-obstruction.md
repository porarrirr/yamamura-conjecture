# In every highest harmonic band, the leading unit has forced sign

Refs #1 (exploration), #202 (actual leading-band resultant),
#240/#249 (trace pushforwards), #355/#385 (the band-ten result at
11), and #398 (prime-root census). This is a precise obstruction
to using a highest-band **leading unit** as a witness at degrees
n≡1 mod 4. Singular reductions are outside the local-square
conclusion.

For every odd prime p and odd positive n, write over F_p

    P(X) = (p−1) Σ_(j=1)^(p−1) X^(j−1)/j,
    G_n(X) = Σ_(j=0)^(n−1) X^j.

There are explicit monic trace polynomials B_n and C_p of degrees
(n−1)/2 and (p−3)/2, respectively, such that

    Res(P,G_n) = n · Res(B_n,C_p)^2.

The identity holds with zero residues included, and also when
p divides n. In particular, for an actual odd degree n with
(p−1)p^e ≤ n < p^(e+1), e≥1, if this leading resultant is nonzero,
the rational discriminant has the local square class of
(−1)^((n−1)/2). This extends the band-ten **unit** obstruction at
11 to every odd prime and every nonsingular odd degree; it does
not replace the Hensel analysis of zeros in #385.

## Proof of the exact identity

The monic polynomial P has degree p−2. Reversing its coefficient
list negates it, because the coefficient at j−1 has partner at
p−1−j with denominator p−j ≡ −j. Consequently P(1)=0 in the odd
characteristic. Put Q=P/(X−1). Since the reciprocal of X−1 is
−(X−1), cancellation of X−1 in the polynomial ring shows that
Q is monic reciprocal of even degree p−3.

If A is a monic reciprocal polynomial of degree 2h with
coefficients a_i, define its centered trace polynomial by

    T_A(Y)=a_h + Σ_(j=1)^h a_(h+j) D_j(Y),
    D_0=2,  D_1=Y,  D_(j+1)=Y D_j−D_(j−1).

Then A(X)=X^h T_A(X+X⁻¹) in the Laurent polynomial ring, and
T_A is monic of degree h. Take B_n=T_(G_n), C_p=T_Q.

If p divides n, then 1 is a common root of P and G_n, so both
sides of the claimed identity are zero. Otherwise, the
nonidentity n-th roots of unity are all distinct and none is
self-inverse, because n is odd. Pair them as {z,z⁻¹}.
The traces z+z⁻¹ are exactly the roots of B_n, one per pair:
its degree is the number of pairs, and any given trace has
at most two preimages, both roots of U²−YU+1. Each pair
contributes C_p(z+z⁻¹)² to the product of Q values, since the
powers z^((p−3)/2) and z^(-(p−3)/2) cancel. The factors z−1
over all nonidentity roots multiply to G_n(1)=n. Resultant
orientation has positive sign since n−1 is even. This proves
the formula, even when a trace is a common root of B_n and C_p.

## Consequence for the actual discriminant

Let L=lcm(1,…,n) and I=Res(L·F_n,G_n), with the actual degrees.
In band p−1 the leading reduction of #202 gives

    I mod p = c^(n−1) · Res(P,G_n),    c ≠ 0.

The actual discriminant identity gives
L^(n−1) disc(F_n) = (−1)^((n−1)/2)·n·I for odd n.
Therefore its residue is

    (−1)^((n−1)/2) · [c^((n−1)/2) · n · Res(B_n,C_p)]².

When the leading resultant is nonzero this is a unit after
the scaling by the rational square L^(n−1). The odd-prime
local square criterion now proves the claim. When that
resultant is zero, nothing here implies a square in ℚ_p.

## Reproduction and status

The standard-library Python replay compares independent
Euclidean resultants in the original and smaller trace
dimensions, on p=3,…,97 prime and all odd n≤163, including
ramified inputs and zeros:

~~~sh
python3 Yamamura/Research/check_top_band_reciprocal.py
~~~

This is a mathematical obstruction with exact finite-arithmetic
controls, not a refutation of Yamamura. Lean 4.36.0 now contains
`Yamamura.Research.TopBandReciprocal`: kernel-reduced exact
coefficient-list controls for the negated-reversal and reciprocal
quotient properties at `p=3,5,7`, twenty modular trace-identity
output controls at `p=3,5,7,11`, and the arithmetic proof that the
relevant sign exponent is even for `n=4k+1`. The polynomial
reciprocal-to-centered-trace resultant identity, Euclidean
resultant construction, and local-field bridge remain unformalized.
Local verification: PASS 1968 exact resultant versus half-degree
trace checks (141 zeros, 106 ramified); PASS 8 repository unit
tests; `python3 scripts/verify.py --report .lake/imports.json`
passed (4196 build jobs plus kernel replay and audit). The first remaining formal goal
is the reciprocal-to-centered-trace resultant identity; the global
remaining goal is a witness in a different band, or analysis of a
singular one.

## Lean verification status

`Yamamura.Research.TopBandReciprocal` now compiles under Lean 4.36 and is kernel-checked: top-band coefficients are negated reversals, quotient coefficients are reciprocal, and exact Euclidean-resultant trace controls `full = n·smaller² mod p` at p=3,5,7. Registered as graph node `top-band-reciprocal-input`. The exact finite-field identity `Res(P,G_n)=n·Res(B_n,C_p)²` as a polynomial theorem and the half-degree trace polynomials remain unformalized.
