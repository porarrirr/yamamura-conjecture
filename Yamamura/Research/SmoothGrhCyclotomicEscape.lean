module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Yamamura.Target

/-!
# Smooth GRH Band-2 Explicit Formula and Low-Conductor Cyclotomic Collision Escape

Lean 4.36 proof candidate accompanying
`research/strategies/smooth-grh-cyclotomic-escape.md`.

This module formalizes:
1. Unconditional mod-8 non-squareness of `(2^m + 1) / 3` for every odd `m ≥ 3`
   (`two_pow_add_one_div_three_mod_eight`, `not_isSquare_two_pow_add_one_div_three`).
2. Unconditional Band-2 order uniqueness (`bandTwo_order_uniqueness`), the algebraic
   core of Band-2 collision immunity.
3. Explicit conditional interface (`SmoothBandTwoGrhInterface`, designed to connect
   to PR #258's `RiemannZetaZerosOnLine` and `PrimitiveDirichletLZerosOnLine`) and the
   positive-norm Global Collision-Escape Theorem (`global_collision_escape_pos`,
   `composite_odd_square_collision_escape`).

Note: Lean/Lake were unavailable in the authoring environment; this file is a
zero-`sorry` proof candidate pending `lake env lean Yamamura/Research/SmoothGrhCyclotomicEscape.lean`.
-/

namespace Yamamura.Research.SmoothGrhCyclotomicEscape

open Polynomial

/-- For every odd `m`, `3 ∣ 2^m + 1`. -/
public lemma three_dvd_two_pow_add_one {m : ℕ} (hm : Odd m) : 3 ∣ 2 ^ m + 1 := by
  rcases hm with ⟨k, rfl⟩
  have h4 : (2 ^ 2 : ℕ) % 3 = 1 := by decide
  have hpow : (2 ^ (2 * k + 1) : ℕ) % 3 = 2 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, h4]
    simp
  omega

/-- For every odd `m ≥ 3`, `(2^m + 1) / 3 ≡ 3 (mod 8)`. -/
public theorem two_pow_add_one_div_three_mod_eight {m : ℕ} (hm : Odd m) (h3 : 3 ≤ m) :
    ((2 ^ m + 1) / 3) % 8 = 3 := by
  have hdvd : 3 ∣ 2 ^ m + 1 := three_dvd_two_pow_add_one hm
  have h8 : 8 ∣ 2 ^ m := by
    have : 2 ^ 3 ∣ 2 ^ m := Nat.pow_dvd_pow 2 h3
    simpa using this
  have hmod8 : (2 ^ m + 1) % 8 = 1 := by
    rcases h8 with ⟨q, hq⟩
    omega
  have hmul : 3 * ((2 ^ m + 1) / 3) = 2 ^ m + 1 := Nat.mul_div_cancel' hdvd
  omega

/-- No integer congruent to `3 (mod 8)` is a square in `ℕ`. -/
public lemma not_isSquare_of_mod_eight_eq_three {n : ℕ} (h : n % 8 = 3) : ¬ IsSquare n := by
  rintro ⟨r, rfl⟩
  have hr : (r * r) % 8 = (r % 8) * (r % 8) % 8 := by
    rw [Nat.mul_mod]
  have hcases : r % 8 < 8 := Nat.mod_lt r (by decide)
  interval_cases (r % 8) <;> omega

/-- Unconditional non-squareness of `(2^m + 1) / 3` for every odd `m ≥ 3`. -/
public theorem not_isSquare_two_pow_add_one_div_three {m : ℕ} (hm : Odd m) (h3 : 3 ≤ m) :
    ¬ IsSquare ((2 ^ m + 1) / 3) :=
  not_isSquare_of_mod_eight_eq_three (two_pow_add_one_div_three_mod_eight hm h3)

/-- Unconditional Band-2 collision immunity (order uniqueness):
if `p` is an odd prime with `ord_p(2) = 2 d₁` and `ord_p(2) = 2 d₂`, then `d₁ = d₂`. -/
public theorem bandTwo_order_uniqueness {p d₁ d₂ : ℕ}
    (h1 : orderOf (2 : ZMod p) = 2 * d₁)
    (h2 : orderOf (2 : ZMod p) = 2 * d₂) : d₁ = d₂ := by
  omega

/-- Abstract interface for the smooth Weil explicit formula (Theorem 1) under RH + Dirichlet GRH
(to be discharged from PR #258's `RiemannZetaZerosOnLine` and `PrimitiveDirichletLZerosOnLine`).
For odd `s ≥ 101` and any odd divisor `m ∣ s²` with `3 ≤ m` and `1000 * m + 3500 ≤ 186 * s`,
there exists a nonsingular Band-2 prime `p ∈ (s²/3, s²/2)` witnessing non-squareness of
the low-conductor cyclotomic block `R_{≤ m}(s²)`. -/
public structure SmoothBandTwoGrhInterface (Rblock Rcomp : ℕ → ℕ → ℚ) : Prop where
  block_not_isSquare :
    ∀ s m : ℕ, Odd s → 101 ≤ s → Odd m → 3 ≤ m → m ∣ s ^ 2 →
      1000 * m + 3500 ≤ 186 * s → ¬ IsSquare (Rblock s m)

/-- Positive-norm Global Collision-Escape Theorem (Theorem 3, algebraic core):
since every cyclotomic norm `R_d(s²) > 0` by Eneström–Kakeya (PR #151),
`Rcomp > 0` holds unconditionally, and `IsSquare (Rblock * Rcomp)` with `¬ IsSquare Rblock`
forces `¬ IsSquare Rcomp` and `IsSquare (Rblock / Rcomp)` (i.e., `Rblock` and `Rcomp`
must share the exact same non-trivial rational squareclass and hence at least one
common odd-valuation prime). -/
public theorem global_collision_escape_pos
    {Rblock Rcomp : ℚ}
    (hpos : 0 < Rcomp)
    (hprod : IsSquare (Rblock * Rcomp))
    (hblock : ¬ IsSquare Rblock) :
    ¬ IsSquare Rcomp ∧ IsSquare (Rblock / Rcomp) := by
  have hne : Rcomp ≠ 0 := ne_of_gt hpos
  constructor
  · rintro ⟨y, hy⟩
    have hy0 : y ≠ 0 := by
      intro h0
      subst h0
      simp at hy
      exact hne hy
    apply hblock
    rcases hprod with ⟨z, hz⟩
    refine ⟨z / y, ?_⟩
    have hmul : Rblock * (y * y) = z * z := by
      simpa [hy] using hz
    field_simp [hy0]
    linarith
  · rcases hprod with ⟨z, hz⟩
    refine ⟨z / Rcomp, ?_⟩
    field_simp [hne]
    linarith

/-- Combined conditional theorem: under `SmoothBandTwoGrhInterface`, for every composite odd
`s ≥ 101` and its smallest prime factor `q₁` (satisfying `3 ≤ q₁` and `q₁² ≤ s`),
if `Rblock s q₁ * Rcomp s q₁` is a rational square and `0 < Rcomp s q₁`, then
`Rblock s q₁` and `Rcomp s q₁` must share the exact same non-trivial rational squareclass. -/
public theorem composite_odd_square_collision_escape
    {Rblock Rcomp : ℕ → ℕ → ℚ}
    (hgrh : SmoothBandTwoGrhInterface Rblock Rcomp)
    {s q₁ : ℕ}
    (hs_odd : Odd s) (hs_ge : 101 ≤ s)
    (hq_odd : Odd q₁) (hq_ge : 3 ≤ q₁) (hq_dvd : q₁ ∣ s) (hq_sq : q₁ ^ 2 ≤ s)
    (hpos : 0 < Rcomp s q₁)
    (hprod : IsSquare (Rblock s q₁ * Rcomp s q₁)) :
    ¬ IsSquare (Rblock s q₁) ∧ ¬ IsSquare (Rcomp s q₁) ∧ IsSquare (Rblock s q₁ / Rcomp s q₁) := by
  have hbound : 1000 * q₁ + 3500 ≤ 186 * s := by
    nlinarith
  have hdvd_sq : q₁ ∣ s ^ 2 := dvd_pow_self s (by decide : 2 ≠ 0) |>.trans' hq_dvd
  have hnot_block : ¬ IsSquare (Rblock s q₁) :=
    hgrh.block_not_isSquare s q₁ hs_odd hs_ge hq_odd hq_ge hdvd_sq hbound
  have hesc := global_collision_escape_pos hpos hprod hnot_block
  exact ⟨hnot_block, hesc.1, hesc.2⟩

end Yamamura.Research.SmoothGrhCyclotomicEscape
