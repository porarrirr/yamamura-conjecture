# Kernel certificate for the degree-25 reduction modulo 751

Refs #1, #236 and #280. This module is standalone on main and complements the separate p-adic valuation calculation in #280.

For `f̄ = 1 + ∑_{j=1}^{25} j⁻¹ X^j ∈ 𝔽₇₅₁[X]`, the Lean declarations `res25_inv` and `specFactor` check the exact identity

```
f̄ = -30⋅(X−261)⋅(X−80)²⋅g⋅h
```

where the coefficient lists for `g` and `h` in ascending order are `gs` and `hs`. The two displayed higher-degree factors are coprime by an explicit Bézout identity, `specCoprime`. List arithmetic is checked by `decide +kernel`, then transported to Mathlib polynomials by proven addition, multiplication and trailing-zero invariance. No external program is in the trust base.

The module also proves a sound binary modular-exponentiation interface. Long reduction only needs to preserve the class in `AdjoinRoot`; its proof does not rely on a degree bound or an irreducibility assumption. `dvd_of_frob_eq_X` turns a checked result into a divisibility by `X^(751^d) − X`. The independent finite-field lemma `algEquiv_pow_fixed_of_frob_fixed` proves that if a residue is fixed by the `d`th Frobenius power, it is fixed by the `d`th power of every automorphism over the finite base field.

The generated modules `StructuralResidue25FrobG` and
`StructuralResidue25FrobH` now prove the concrete divisibilities
`g ∣ X^(751^5) − X` and `h ∣ X^(751^17) − X`. They do not
compute either huge exponent as a polynomial. For each 751st-power
step the generator supplies short identities `a b = m q + r`
in `𝔽₇₅₁[X]`, with `m = g` or `h`. Lean checks those identities
individually and composes the powers in the quotient by `m`.
The displayed coefficients are not trusted.

`StructuralResidue25Orbit` proves the factorization in its geometric
form, that the complement is separable and does not vanish at 80,
and that 80 is exactly double after every field extension. It also
proves that the 85th power of every automorphism of a finite extension
of `𝔽₇₅₁` over `𝔽₇₅₁` fixes every complementary root: the linear
factor is fixed already, and 85 is divisible by 5 and 17.

The generic `StructuralResidueFibers` lemma counts the roots in a
reduction fiber with multiplicity for an already split monic polynomial.
Applying it to the actual p-adic splitting field still requires an
integral model whose roots lift, identification of its reduction with
the certified polynomial, and compatibility of the automorphism action
with reduction. The p-adic exchange, and uniform prime selection in
the remaining odd-square quarter, are not conclusions of this PR.

Regenerate the certificate sources (Python 3 standard library only):

```sh
for factor in G H; do
  python3 scripts/generate_residue25_frobenius.py "$factor" \
    "Yamamura/Research/StructuralResidue25Frob$factor.lean"
done
```

Replay from the repository root on Lean/Mathlib 4.36.0:

```sh
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/residue25.json
```
