module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Recovering many restrictions from a sampled table of signed tests -/

public section
namespace Yamamura.Research.SignedBandLists

open Finset

/-- A bounded score with large average has many high entries. -/
private theorem many {I : Finset ℕ} (f : ℕ → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hu : ∀ i ∈ I, f i ≤ 1) (h : 2 * d * I.card ≤ ∑ i ∈ I, f i) :
    d * I.card ≤ ((I.filter fun i => d ≤ f i).card : ℝ) := by
  have hab : ∑ i ∈ I, f i ≤ ∑ i ∈ I, (d + if d ≤ f i then (1 : ℝ) else 0) := by
    apply sum_le_sum
    intro i hi
    split <;> linarith [hu i hi]
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const,
    nsmul_eq_mul, mul_one] at hab
  linarith

/-- A proxy table g uniformly approximates the true column averages F.
Either many actual column labels land in short lists, or many rows score
highly against the long lists. The proxy does not have to be random. -/
theorem alternative (R S : Finset ℕ) (hR : 0 < R.card) (hS : 0 < S.card)
    (y : ℕ → ℕ) (Y : ℕ → Finset ℕ) (hy : ∀ s ∈ S, y s ∈ Y s)
    (f : ℕ → ℕ → ℕ → ℝ) (hu : ∀ r ∈ R, ∀ s ∈ S, ∀ t ∈ Y s, f r s t ≤ 1)
    (F g : ℕ → ℕ → ℝ) (hF : ∀ s ∈ S, ∀ t ∈ Y s, F s t * R.card = ∑ r ∈ R, f r s t)
    (d : ℝ) (hd : 0 < d)
    (happrox : ∀ s ∈ S, ∀ t ∈ Y s, F s t - d ≤ g s t ∧ g s t ≤ F s t + d)
    (hscore : 8 * d * S.card ≤ ∑ s ∈ S, F s (y s))
    (cut : ℕ → ℕ) :
    let B := fun s => (Y s).filter fun t => 3 * d ≤ g s t
    let L := S.filter fun s => cut s < (B s).card
    let A := fun r s => (∑ t ∈ B s, f r s t) / (B s).card
    2 * d * S.card ≤ ((S.filter fun s => (B s).card ≤ cut s ∧ y s ∈ B s).card : ℝ) ∨
    (2 * d * S.card ≤ (L.card : ℝ) ∧
      d * R.card ≤ ((R.filter fun r => d * L.card ≤ ∑ s ∈ L, A r s).card : ℝ)) := by
  intro B L A
  have hr : (0 : ℝ) < R.card := by exact_mod_cast hR
  have hs : (0 : ℝ) < S.card := by exact_mod_cast hS
  have hbound (s) (h : s ∈ S) : F s (y s) ≤ 1 := by
    apply (mul_le_mul_iff_left₀ hr).mp
    rw [hF s h _ (hy s h), one_mul]
    simpa using sum_le_sum (s := R) (fun r h' => hu r h' s h _ (hy s h))
  have hm := many (I := S) (fun s => F s (y s)) (d := 4*d)
    (by positivity) hbound (by linarith)
  let K := S.filter fun s => (B s).card ≤ cut s ∧ y s ∈ B s
  have hc : 4*d*S.card ≤ (K.card : ℝ) + L.card := by
    refine hm.trans ?_
    rw [← Nat.cast_add]
    apply Nat.cast_le.mpr
    refine le_trans (card_le_card ?_) (card_union_le K L)
    intro s h
    obtain ⟨h, hh⟩ := mem_filter.mp h
    by_cases h' : (B s).card ≤ cut s
    · refine mem_union_left _ (mem_filter.mpr ⟨h, h', mem_filter.mpr ⟨hy s h, ?_⟩⟩)
      linarith [(happrox s h _ (hy s h)).1]
    exact mem_union_right _ (mem_filter.mpr ⟨h, lt_of_not_ge h'⟩)
  by_cases hk : 2*d*S.card ≤ (K.card : ℝ)
  · exact Or.inl hk
  have hl : 2*d*S.card ≤ (L.card : ℝ) := by linarith
  refine Or.inr ⟨hl, ?_⟩
  have hL : (0 : ℝ) < L.card := lt_of_lt_of_le (by positivity) hl
  have hb (s) (h : s ∈ L) : (0 : ℝ) < (B s).card := by
    exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) (mem_filter.mp h).2
  have ha (r) (h : r ∈ R) (s) (h' : s ∈ L) : A r s ≤ 1 := by
    apply (div_le_iff₀ (hb s h')).mpr
    simpa using sum_le_sum (s := B s) (fun t ht =>
      hu r h s (mem_filter.mp h').1 t (mem_filter.mp ht).1)
  have hc' (s) (h : s ∈ L) : 2 * d * R.card ≤ ∑ r ∈ R, A r s := by
    dsimp [A]
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv, sum_comm, le_div_iff₀ (hb s h)]
    calc
      _ = ∑ _t ∈ B s, 2 * d * (R.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro t ht
        obtain ⟨h', h''⟩ := mem_filter.mp ht
        have hS' := (mem_filter.mp h).1
        rw [← hF s hS' t h']
        exact mul_le_mul_of_nonneg_right (by linarith [(happrox s hS' t h').2]) hr.le
  have hp : 2 * d * R.card ≤ ∑ r ∈ R, (∑ s ∈ L, A r s) / L.card := by
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv, sum_comm, le_div_iff₀ hL]
    simpa only [sum_const, nsmul_eq_mul, mul_comm (L.card : ℝ)] using sum_le_sum hc'
  have hh := many (I := R) (fun r => (∑ s ∈ L, A r s) / L.card) hd.le
    (fun r h => (div_le_iff₀ hL).mpr (by simpa using sum_le_sum (ha r h))) hp
  simpa only [le_div_iff₀ hL] using hh

end Yamamura.Research.SignedBandLists
