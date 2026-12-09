# Formalized Core Foundations and Structural Obstructions for Yamamura's Conjecture

## 1. Kernel-Verified Lean 4 Progress

All declarations below are verified in Lean 4.36.0 / Mathlib v4.36.0 via `python3 -m unittest discover -s tests` and `python3 scripts/verify.py` (including independent `leanchecker` replay and standard-axiom audit: only `propext`, `Classical.choice`, `Quot.sound`). `Yamamura/Target.lean` and `research/proof_graph.json` remain unchanged.

### `Yamamura/Research/Core.lean`
- `truncatedLog_coeff`, `truncatedLog_natDegree`, `truncatedLog_leadingCoeff`, `truncatedLog_ne_zero`: exact degree `n` and leading coefficient `1 / n`.
- `truncatedLog_derivative`, `geomSum_mul_X_sub_one`: exact derivative `derivative (truncatedLog n) = geomSum n` and `(X - 1) * geomSum n = X ^ n - 1`.
- `scaledTruncatedLog`, `scaledTruncatedLog_map_rat`: cleared-denominator integer polynomial `L_n * F_n(X) ∈ ℤ[X]`.
- `pow_dvd_lcmRange_and_not_succ`, `scaledTruncatedLog_coeff_mod_prime_eq_zero`, `scaledTruncatedLog_band1_mod_prime`: Band-`m` vanishing and exact Band-1 modular reduction `scaledTruncatedLog n ≡ c * X^(p^e) (mod p)` with `c ≠ 0` whenever `p ^ e ≤ n < 2 * p ^ e`.
- `truncatedLog_separable`: **unconditional separability** of `truncatedLog n` over `ℚ` for all `n ≥ 1`, proved via Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`), Band-1 reduction, and Gauss's lemma.

### `Yamamura/Research/PrimeIrreducibility.lean`
- `scaledTruncatedLog_isPrimitive`: `scaledTruncatedLog n` is primitive in `ℤ[X]` for every `n : ℕ`.
- `scaledTruncatedLog_irreducible_of_prime`: `scaledTruncatedLog p` satisfies Eisenstein's criterion at `(p)` for every prime `p`.
- `truncatedLog_irreducible_of_prime`: **unconditional irreducibility** of `truncatedLog p` over `ℚ` for every prime `p`.

### `Yamamura/Research/RealRootsAndGalois.lean`
- `truncatedLogReal_pos_of_even`, `card_rootSet_real_of_even`: for every even `n ≥ 2`, `F_n(x) > 0` on all of `ℝ` (hence `0` real roots).
- `truncatedLogReal_strictMono_of_odd`, `card_rootSet_real_of_odd`: for every odd `n ≥ 1`, `F_n` is strictly increasing on `ℝ` and has a unique real root.
- `perm_involution_sign`: for any involution `σ` on a finite type `α` with `r` fixed points, `sign σ = (-1) ^ ((|α| - r) / 2)`.
- `sign_galActionHom_conjGal_even`, `sign_galActionHom_conjGal_odd`, `exists_odd_perm_of_mod_four_two_or_three`, `truncatedLog_gal_not_le_alternating`: for every `n ≡ 2, 3 (mod 4)`, complex conjugation yields an odd permutation in `Gal(F_n / ℚ)`, so `Gal(F_n / ℚ)` is not contained in `A_n` (bypassing discriminant/resultant machinery entirely).
- `yamamura_of_mod_four_two_or_three_of_alternating`: conditional proof of `Gal(F_n / ℚ) ≃* S_n` for all `n ≡ 2, 3 (mod 4)` assuming `A_n ≤ range (galActionHom (truncatedLog n) ℂ)`.
- `yamamura_one`, `yamamura_two`, `yamamura_three`: **unconditional proofs** of `Nonempty ((truncatedLog n).Gal ≃* Equiv.Perm (Fin n))` for `n = 1, 2, 3`.

## 2. Precise Obstruction to Complete Resolution

By Shokri–Shaffaf–Taleb (2019), `Gal(F_n / ℚ) ⊇ A_n` for all `n ≥ 1`, so for `n ≥ 2`, `Gal(F_n / ℚ) ≃ S_n` is equivalent to `disc(F_n) ∉ (ℚ^×)^2`.
By the local-global principle for squares in `ℚ^×`, any proof for `n ≡ 1 (mod 4)` must either (A) exhibit a local prime witness `p` with `disc(F_n) ∉ (ℚ_p^×)^2`, or (B) give a global obstruction preventing `P_n = Res(G_n, L_n F_n)` from being a square (up to `n`-smooth factors).

1. **Odd square degrees `n = s^2` (primary bottleneck)**:
   - `disc(F_n) > 0`, ruling out the archimedean place.
   - Band `m = 1` (`p^e ≤ n < 2 p^e`) yields `disc(F_n) ≡ n = s^2 ≡ 1 (mod (ℚ_p^×)^2)`, so all Band-1 primes fail unconditionally.
   - Any fixed finite set `S` of primes misses infinitely many odd squares `n = s^2` (PRs #5–#9, #23), and no uniform `o(sqrt(log n log log n))` local witness bound holds (PR #23).
   - Variable-prime Band `m = 2` (`p ∈ (n/3, n/2]`) reduces to `((3(2^n + 1)) / p) = -1`. For a single `n`, `D = 3(2^n + 1)` has `log D ≈ n log 2`, while `p ≤ n/2` is only `O(log D)`. Proving the existence of a quadratic nonresidue `p ≤ n/2` for a single `D ≈ 2^n` is beyond even GRH (which yields `O((log D)^2) = O(n^2)`), even though density-1 results hold unconditionally (PR #49).
   - Primes `p > n` divide `disc(F_n)` via `P_n = Res(G_n, L_n F_n)` of size `~ e^(n^2)`, where even valuation `v_p(P_n) = 2` occurs (e.g., `v_4019(P_15) = 2`).
2. **Non-square `n = d t^2 ≡ 1 (mod 4)` with large squarefree kernel `d ≈ n`**:
   - Band `m = 1` needs a prime `p ∈ (n/2, n]` with `(d / p) = -1`; this holds for all sufficiently large `n` under GRH, but unconditionally hits the Linnik/Siegel-zero barrier at scale `n ≈ d`.

## 3. Highest-Leverage Next Steps

1. **Formalization (directly reachable)**:
   - Formalize the discriminant–resultant identity `disc(F_n) = (-1)^(n(n-1)/2) n Res(F_n, G_n)` and the `n ≡ 0 (mod 4)` case via Band-1 at a Bertrand prime `ℓ ∈ (n/2, n)` (`v_ℓ(disc(F_n)) = -(n - 1)` is odd).
   - Formalize general irreducibility of `truncatedLog n` (two Bertrand/Ramanujan primes in `(n/2, n)` for `n ≥ 14`, plus Newton-polygon degree constraints) and `Gal(F_n / ℚ) ⊇ A_n` via Jordan's theorem on a `p`-cycle.
2. **Mathematical research (attacking the core obstruction)**:
   - Investigate global Diophantine or cyclotomic-norm obstructions on `N_{ℚ(ζ_d)/ℚ}(F_n(ζ_d))` for `n = q^(2k)` (where `n` has only `k` cyclotomic factors) that do not rely on a single small local prime `p ≤ n`.
   - For non-square `n = d t^2` with large `d`, investigate combining `p ∣ d` ramified valuations with Band-1 and Band-2 simultaneously to eliminate the Linnik gap for composite `d`.
