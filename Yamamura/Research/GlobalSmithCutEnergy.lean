import Mathlib

namespace Yamamura.Research.GlobalSmithCutEnergy

theorem cut_polarization (a b : ℤ) :
    (a + b)^2 = (a - b)^2 + 4 * a * b := by
  ring

theorem square_parity (a : ℤ) : a^2 % 2 = a % 2 := by
  have h : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rw [pow_two, Int.mul_emod]
  rcases h with h | h <;> rw [h] <;> norm_num

theorem two_block_average {ι : Type*} (s : Finset ι) (a b : ι → ℤ) :
    (s.sum fun i => (a i + b i)^2) +
      (s.sum fun i => (a i - b i)^2) =
        2 * (s.sum fun i => (a i)^2 + (b i)^2) := by
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem two_block_min_le {ι : Type*} (s : Finset ι) (a b : ι → ℤ) :
    min (s.sum fun i => (a i + b i)^2)
        (s.sum fun i => (a i - b i)^2) ≤
      s.sum (fun i => (a i)^2 + (b i)^2) := by
  have h := two_block_average s a b
  rcases le_total (s.sum fun i => (a i + b i)^2)
      (s.sum fun i => (a i - b i)^2) with hl | hr
  · rw [min_eq_left hl]
    omega
  · rw [min_eq_right hr]
    omega


/-- Exact hard compression dimensions. -/
theorem hard_compression_dimensions :
    3579 ^ 2 = 12809241 ∧
    3 * 2 ^ 22 ≤ 12809241 ∧ 12809241 < 7 * 2 ^ 21 ∧
    0 < 4 := by
  exact ⟨rfl, by decide, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    10000 + 160000 + 3 = 170003 := by
  rfl

end Yamamura.Research.GlobalSmithCutEnergy
