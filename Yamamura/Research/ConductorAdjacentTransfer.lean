module

public import Yamamura.Research.AdjacentHarmonic
public import Yamamura.Research.ConductorBandSeparation
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Totient

/-! # From an auxiliary integral resultant to the actual conductor product

Here `p` specifies the common denominator of the auxiliary rows, and
`r` is the different prime used to test their quadratic characters.
-/

@[expose] public section

namespace Yamamura.Research.ConductorAdjacentTransfer

open Polynomial AdjacentHarmonic ConductorBandSeparation

noncomputable def auxiliary (p j d : ℕ) : ℤ :=
  (cyclotomic d ℤ).resultant (cleared p j)

variable {p j r n e : ℕ} [Fact r.Prime]

private theorem scale_unit (hr : 2*p+1 < r) : (bandLCM (2*p+1) : ZMod r) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  have hr' : r.Prime := Fact.out
  simpa using prime_pow_not_dvd_bandLCM (a:=1) (n:=2*p+1) hr' (by decide) (by simpa)

/-- Clearing the auxiliary digit is invertible at the testing prime. -/
theorem map_auxiliary (hr : 2*p+1 < r) (hj : j ≤ 2*p+1) :
    (cleared p j).map (Int.castRingHom (ZMod r)) =
      C (bandLCM (2*p+1) : ZMod r) * digit r j := by
  simp only [cleared, digit, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, Finset.mul_sum]
  simp only [map_natCast]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i+1 ≤ 2*p+1 := le_trans (Finset.mem_range.mp hi) hj
  have hne : ((i+1 : ℕ) : ZMod r) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (hi'.trans_lt hr)
  have hD := dvd_bandLCM (2*p+1) (i+1) (by omega) hi'
  have hc : ((bandLCM (2*p+1) / (i+1) : ℕ) : ZMod r) =
      (bandLCM (2*p+1) : ZMod r) * ((i+1 : ℕ) : ZMod r)⁻¹ := by
    rw [← div_eq_mul_inv, eq_div_iff hne, ← Nat.cast_mul, Nat.div_mul_cancel hD]
  change C ((bandLCM (2*p+1) / (i+1) : ℕ) : ZMod r) * X^(i+1) =
    C (bandLCM (2*p+1) : ZMod r) * (C (((i+1 : ℕ) : ZMod r)⁻¹) * X^(i+1))
  rw [hc, C_mul, mul_assoc]

theorem auxiliary_mod (hr : 2*p+1 < r) (hj : j ≤ 2*p+1) (d : ℕ) :
    (auxiliary p j d : ZMod r) =
      (bandLCM (2*p+1) : ZMod r)^d.totient * test r j d := by
  unfold auxiliary test
  rw [cast_resultant _ _ (cyclotomic.monic _ _), map_cyclotomic, map_auxiliary hr hj,
    natDegree_C_mul (scale_unit hr), resultant_C_mul_right, natDegree_cyclotomic]

/-- The two sets of character signs agree, with zero distinguished. -/
theorem auxiliary_sign (hr : 2*p+1 < r) (hj : j ≤ 2*p+1)
    {d : ℕ} (hd : 2 < d) :
    ((auxiliary p j d : ZMod r) ≠ 0 ↔ test r j d ≠ 0) ∧
    (IsSquare (auxiliary p j d : ZMod r) ↔ IsSquare (test r j d)) := by
  rw [auxiliary_mod hr hj]
  have hx := pow_ne_zero d.totient (scale_unit hr)
  have hs := (Nat.totient_even hd).isSquare_pow (bandLCM (2*p+1) : ZMod r)
  refine ⟨by simp only [ne_eq, mul_eq_zero, hx, false_or], ?_, hs.mul⟩
  intro h
  have h' := h.mul hs.inv
  rwa [mul_comm _ (test r j d), mul_assoc, mul_inv_cancel₀ hx, mul_one] at h'

/-- A negative auxiliary character certifies nonsquareness of the actual
conductor product on the same subset, including mixed conductors. -/
theorem nonsquare_of_auxiliary (hr : 2*p+1 < r) (hj : j ≤ 2*p+1)
    (he : 0 < e) (hl : r^e ≤ n) (hu : n < r^(e+1)) (hband : n / r^e = j)
    {s : Finset ℕ} (hs : ∀ d ∈ s, 2 < d)
    (ht : ¬ IsSquare ((∏ d ∈ s, auxiliary p j d : ℤ) : ZMod r)) :
    ¬ IsSquare (∏ d ∈ s, packet n d) := by
  apply nonsquare_product he hl hu hs
  rw [hband]
  intro h
  apply ht
  simp only [Int.cast_prod, auxiliary_mod hr hj, Finset.prod_mul_distrib]
  exact (Finset.isSquare_prod _ fun d hd => (Nat.totient_even (hs d hd)).isSquare_pow _).mul h

/-- To obtain triangular separation of the actual columns, it suffices to
prescribe a separating residue character on each auxiliary row. -/
theorem separates_of_auxiliary {s : Finset ℕ} (hs : ∀ d ∈ s, 2 < d)
    (h : ∀ d ∈ s, ∃ p j r e : ℕ, r.Prime ∧ 2*p+1 < r ∧ j ≤ 2*p+1 ∧
      0 < e ∧ r^e ≤ n ∧ n < r^(e+1) ∧ n / r^e = j ∧
      ¬ IsSquare (auxiliary p j d : ZMod r) ∧
      ∀ b ∈ s, b < d → (auxiliary p j b : ZMod r) ≠ 0 ∧
        IsSquare (auxiliary p j b : ZMod r)) :
    Separates n s := by
  intro d hd
  obtain ⟨p, j, r, e, hr', hr, hj, he, hl, hu, hband, hn, hb⟩ := h d hd
  let : Fact r.Prime := ⟨hr'⟩
  refine ⟨r, e, hr', he, hl, hu, ?_⟩
  rw [hband]
  refine ⟨fun hsq => hn ((auxiliary_sign hr hj (hs d hd)).2.mpr hsq), ?_⟩
  intro b hbs hbd
  obtain ⟨hu', hv⟩ := auxiliary_sign hr hj (hs b hbs)
  exact ⟨hu'.mp (hb b hbs hbd).1, hv.mp (hb b hbs hbd).2⟩

end Yamamura.Research.ConductorAdjacentTransfer
