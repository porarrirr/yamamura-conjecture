import Mathlib

/-! Elementary candidate for the global mixed-conductor lifting-kernel cut.
The actual cyclotomic support and valuation bridge is proved in prose only.
Not compiled in the submitting environment. -/

namespace Yamamura.Research.MixedConductorLiftKernel

theorem defect_lt_root (J B s : ℕ) (hB : 0 < B) (hs : 0 < s)
    (h : J * (J + 1) * B ≤ s * s) : J < s := by
  by_contra! hJs
  have h₁ : s * (s + 1) ≤ J * (J + 1) :=
    Nat.mul_le_mul hJs (Nat.add_le_add_right hJs 1)
  have h₂ : J * (J + 1) ≤ J * (J + 1) * B := by
    calc
      J * (J + 1) = J * (J + 1) * 1 := by simp
      _ ≤ J * (J + 1) * B := Nat.mul_le_mul_left _ (by omega)
  nlinarith [h₁, h₂]

theorem cut_odd (a b : ℕ) (ha : a % 2 = 1) (hb : b % 2 = 0) :
    (a + b) % 2 = 1 := by omega

theorem product_pow_eq_one {ι M : Type*} [CommMonoid M]
    (S : Finset ι) (f : ι → M) (k : ℕ)
    (h : ∀ i ∈ S, f i ^ k = 1) : (∏ i ∈ S, f i) ^ k = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have ha' : f a ^ k = 1 := h a (by simp)
    have hs' : ∀ i ∈ S, f i ^ k = 1 :=
      fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, mul_pow, ha', ih hs', one_mul]

theorem exists_factor_pow_ne_one {ι M : Type*} [CommMonoid M]
    (S : Finset ι) (f : ι → M) (k : ℕ)
    (h : (∏ i ∈ S, f i) ^ k ≠ 1) : ∃ i ∈ S, f i ^ k ≠ 1 := by
  classical
  by_contra! hn
  exact h (product_pow_eq_one S f k hn)


/-- Exact hard-degree dimensions for the principal controls. -/
theorem hard_control_dimensions :
    85683 ^ 2 = 7341576489 ∧
    3 * 2 ^ 31 ≤ 7341576489 ∧ 7341576489 < 7 * 2 ^ 30 ∧
    119 ^ 2 = 14161 ∧
    3 * 2 ^ 12 ≤ 14161 ∧ 14161 < 7 * 2 ^ 11 := by
  exact ⟨rfl, by decide, by decide, rfl, by decide, by decide⟩

/-- Exact strict lift-defect dimensions. -/
theorem strict_lift_defect_dimensions :
    371293 > 85682 ∧ 119 > 118 := by
  exact ⟨by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    302 + 4 + 2 = 308 := by
  rfl

end Yamamura.Research.MixedConductorLiftKernel
