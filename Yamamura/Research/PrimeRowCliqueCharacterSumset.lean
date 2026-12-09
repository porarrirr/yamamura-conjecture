import Mathlib

namespace Yamamura.Research.PrimeRowCliqueCharacterSumset

/-- Each prime contributes one choice, not an arbitrary sum of edge labels. -/
def Reach {ι G : Type*} [AddMonoid G] (allowed : ι → Set G) :
    List ι → Set G
  | [] => {0}
  | p :: ps => {v | ∃ a ∈ allowed p, ∃ b ∈ Reach allowed ps, v = a + b}

/-- Elementary candidate for the necessity of the finite row-sumset test. -/
theorem sum_mem_reach {ι G : Type*} [AddMonoid G]
    (allowed : ι → Set G) (rows : ι → G) (ps : List ι)
    (h : ∀ p ∈ ps, rows p ∈ allowed p) :
    (ps.map rows).sum ∈ Reach allowed ps := by
  induction ps with
  | nil => simp [Reach]
  | cons p ps ih =>
    change ∃ a ∈ allowed p, ∃ b ∈ Reach allowed ps,
      rows p + (ps.map rows).sum = a + b
    exact ⟨rows p, h p (by simp), (ps.map rows).sum,
      ih (fun q hq => h q (by simp [hq])), rfl⟩

/-- Arithmetic part only; the cyclotomic capacity is a separate paper lemma. -/
theorem example_capacity (r : ℕ) (h : 826950 * r ≤ 1798281) :
    r ≤ 2 := by omega

theorem example_pair_passes : 2 * 826950 ≤ 1798281 := by norm_num

end Yamamura.Research.PrimeRowCliqueCharacterSumset
