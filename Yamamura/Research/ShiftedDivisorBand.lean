module

public import Mathlib

@[expose] public section

/-! Elementary field sign reductions for shifted second-band witnesses.
Kernel-checked sign reductions; cyclotomic prime-existence and resultant-transfer obligations
are recorded separately in the accompanying research note. -/

namespace Yamamura.Research.ShiftedDivisorBand

public theorem minusTwo_even_nonsquare {K : Type*} [Field K] {n : ℕ}
    (hn : 2 ≤ n) (h3 : (3 : K) ≠ 0)
    (hpow : (2 : K) ^ (n - 2) = -1)
    (hns : ¬ ∃ x : K, x ^ 2 = -1) :
    ¬ ∃ x : K, x ^ 2 = ((2 : K) ^ n + 1) / 3 := by
  have hp : (2 : K) ^ n = -4 := by
    calc
      (2 : K) ^ n = (2 : K) ^ (n - 2 + 2) := by rw [Nat.sub_add_cancel hn]
      _ = (2 : K) ^ (n - 2) * (2 : K) ^ 2 := pow_add _ _ _
      _ = -4 := by rw [hpow]; norm_num
  have hv : ((2 : K) ^ n + 1) / 3 = -1 := by
    apply (div_eq_iff h3).2
    rw [hp]
    ring
  rintro ⟨x, hx⟩
  exact hns ⟨x, hx.trans hv⟩

public theorem minusTwo_odd_nonsquare {K : Type*} [Field K] {n : ℕ}
    (hn : 2 ≤ n) (h3 : (3 : K) ≠ 0)
    (hpow : (2 : K) ^ (n - 2) = 1)
    (hns : ¬ ∃ x : K, x ^ 2 = 15) :
    ¬ ∃ x : K, x ^ 2 = ((2 : K) ^ n + 1) / 3 := by
  have hp : (2 : K) ^ n = 4 := by
    calc
      (2 : K) ^ n = (2 : K) ^ (n - 2 + 2) := by rw [Nat.sub_add_cancel hn]
      _ = (2 : K) ^ (n - 2) * (2 : K) ^ 2 := pow_add _ _ _
      _ = 4 := by rw [hpow]; norm_num
  rintro ⟨x, hx⟩
  have he := (eq_div_iff h3).1 hx
  apply hns
  refine ⟨3 * x, ?_⟩
  calc
    (3 * x) ^ 2 = 3 * (x ^ 2 * 3) := by ring
    _ = 15 := by rw [he, hp]; ring

public theorem plusTwo_odd_nonsquare {K : Type*} [Field K] {n : ℕ}
    (h3 : (3 : K) ≠ 0)
    (hpow : (2 : K) ^ (n + 2) = 1)
    (hns : ¬ ∃ x : K, x ^ 2 = 15) :
    ¬ ∃ x : K, x ^ 2 = ((2 : K) ^ n + 1) / 3 := by
  have hp : (2 : K) ^ n * 4 = 1 := by
    calc
      (2 : K) ^ n * 4 = (2 : K) ^ n * (2 : K) ^ 2 := by norm_num
      _ = (2 : K) ^ (n + 2) := (pow_add _ _ _).symm
      _ = 1 := hpow
  rintro ⟨x, hx⟩
  have he := (eq_div_iff h3).1 hx
  apply hns
  refine ⟨6 * x, ?_⟩
  calc
    (6 * x) ^ 2 = 12 * (x ^ 2 * 3) := by ring
    _ = 12 * ((2 : K) ^ n + 1) := by rw [he]
    _ = 3 * ((2 : K) ^ n * 4) + 12 := by ring
    _ = 15 := by rw [hp]; ring

public theorem minusThree_nonsquare {K : Type*} [Field K] {n : ℕ}
    (hn : 3 ≤ n) (h3 : (3 : K) ≠ 0)
    (hpow : (2 : K) ^ (n - 3) = 1)
    (hns : ¬ ∃ x : K, x ^ 2 = 3) :
    ¬ ∃ x : K, x ^ 2 = ((2 : K) ^ n + 1) / 3 := by
  have hp : (2 : K) ^ n = 8 := by
    calc
      (2 : K) ^ n = (2 : K) ^ (n - 3 + 3) := by rw [Nat.sub_add_cancel hn]
      _ = (2 : K) ^ (n - 3) * (2 : K) ^ 3 := pow_add _ _ _
      _ = 8 := by rw [hpow]; norm_num
  have hv : ((2 : K) ^ n + 1) / 3 = 3 := by
    apply (div_eq_iff h3).2
    rw [hp]
    ring
  rintro ⟨x, hx⟩
  exact hns ⟨x, hx.trans hv⟩

public theorem plusThree_odd_nonsquare {K : Type*} [Field K] {n : ℕ}
    (h3 : (3 : K) ≠ 0)
    (hpow : (2 : K) ^ (n + 3) = 1)
    (h2sq : ∃ y : K, y ^ 2 = 2)
    (hns : ¬ ∃ x : K, x ^ 2 = 3) :
    ¬ ∃ x : K, x ^ 2 = ((2 : K) ^ n + 1) / 3 := by
  have hp : (2 : K) ^ n * 8 = 1 := by
    calc
      (2 : K) ^ n * 8 = (2 : K) ^ n * (2 : K) ^ 3 := by norm_num
      _ = (2 : K) ^ (n + 3) := (pow_add _ _ _).symm
      _ = 1 := hpow
  obtain ⟨y, hy⟩ := h2sq
  rintro ⟨x, hx⟩
  have he := (eq_div_iff h3).1 hx
  have hc : (8 * x ^ 2) * 3 = (3 : K) * 3 := by
    calc
      (8 * x ^ 2) * 3 = 8 * (x ^ 2 * 3) := by ring
      _ = 8 * ((2 : K) ^ n + 1) := by rw [he]
      _ = (2 : K) ^ n * 8 + 8 := by ring
      _ = (3 : K) * 3 := by rw [hp]; ring
  have hval : 8 * x ^ 2 = (3 : K) := mul_right_cancel₀ h3 hc
  apply hns
  refine ⟨2 * y * x, ?_⟩
  calc
    (2 * y * x) ^ 2 = 4 * y ^ 2 * x ^ 2 := by ring
    _ = 8 * x ^ 2 := by rw [hy]; ring
    _ = 3 := hval

end Yamamura.Research.ShiftedDivisorBand
