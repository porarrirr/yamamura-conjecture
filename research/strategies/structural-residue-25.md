# Kernel certificate for the degree-25 reduction modulo 751

Refs #1, #236 and #280. This module is standalone on main and complements the separate p-adic valuation calculation in #280.

For `f̄ = 1 + ∑_{j=1}^{25} j⁻¹ X^j ∈ 𝔽₇₅₁[X]`, the Lean declarations `res25_inv` and `specFactor` check the exact identity

```
f̄ = -30⋅(X−261)⋅(X−80)²⋅g⋅h
```

where the coefficient lists for `g` and `h` in ascending order are `gs` and `hs`. The two displayed higher-degree factors are coprime by an explicit Bézout identity, `specCoprime`. List arithmetic is checked by `decide +kernel`, then transported to Mathlib polynomials by proven addition, multiplication and trailing-zero invariance. No external program is in the trust base.

The module also proves a sound binary modular-exponentiation interface. Long reduction only needs to preserve the class in `AdjoinRoot`; its proof does not rely on a degree bound or an irreducibility assumption. `dvd_of_frob_eq_X` turns a checked result into a divisibility by `X^(751^d) − X`. The independent finite-field lemma `algEquiv_pow_fixed_of_frob_fixed` proves that if a residue is fixed by the `d`th Frobenius power, it is fixed by the `d`th power of every automorphism over the finite base field.

This change alone does not identify the residue fibers of all p-adic roots or prove the existence of a transposition. Even an actual degree-25 transposition would not settle the problem of selecting a prime at every hard odd-square degree.

Replay from the repository root on Lean/Mathlib 4.36.0:

```sh
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/residue25.json
```
