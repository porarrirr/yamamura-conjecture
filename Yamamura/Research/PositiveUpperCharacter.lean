module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum.Prime

public section

/-! Positive signed cuts constrain the residual witness count.  The paper
argument connects the rows to actual cyclotomic norm valuations. -/

namespace Yamamura.PositiveUpperCharacter

open scoped BigOperators

/-- Remove the known rows from a signed count. -/
theorem residual_character {ι : Type*} [DecidableEq ι] (s known : Finset ι)
    (hknown : known ⊆ s) (row : ι → ZMod 2) :
    (∑ p ∈ s \ known, row p) = (∑ p ∈ s, row p) - ∑ p ∈ known, row p := by
  exact eq_sub_of_add_eq (Finset.sum_sdiff hknown)

/-- A positive sign and one nonzero row force another nonzero row. -/
theorem companion {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (row : ι → ZMod 2) (hs : ∑ p ∈ s, row p = 0)
    {a : ι} (ha : a ∈ s) (hne : row a ≠ 0) :
    ∃ b ∈ s, b ≠ a ∧ row b ≠ 0 := by
  by_contra! h
  have ht : (∑ p ∈ s, row p) = row a :=
    Finset.sum_eq_single a (fun b hb hba => h b hb hba) (fun hn => (hn ha).elim)
  exact hne (ht.symm.trans hs)

/-- If the two signed sectors are disjoint, a positive sector with a known
nonzero row and a negative sector supply three distinct rows in total. -/
theorem two_plus_one {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (u v : ι → ZMod 2) (hdisj : ∀ x ∈ s, u x ≠ 0 → v x = 0)
    (hu : ∑ x ∈ s, u x = 0) (hv : ∑ x ∈ s, v x ≠ 0)
    {a : ι} (ha : a ∈ s) (ha' : u a ≠ 0) :
    ∃ b ∈ s, ∃ c ∈ s, b ≠ a ∧ c ≠ a ∧ b ≠ c ∧ u b ≠ 0 ∧ v c ≠ 0 := by
  obtain ⟨b, hb, hba, hb'⟩ := companion s u hu ha ha'
  have hc0 : ∃ c ∈ s, v c ≠ 0 := by
    by_contra! h
    exact hv (Finset.sum_eq_zero h)
  obtain ⟨c, hc, hc'⟩ := hc0
  refine ⟨b, hb, c, hc, hba, ?_, ?_, hb', hc'⟩
  · intro h
    exact hc' (h ▸ hdisj a ha ha')
  · intro h
    exact hc' (h ▸ hdisj b hb hb')

/-- Distinct powers in an Eisenstein uniformizer basis have different
valuation coordinates modulo the absolute ramification degree. -/
theorem eisenstein_coordinate_distinct (e i j v w : ℕ)
    (hi : i < e) (hj : j < e) (hij : i ≠ j) :
    i + e * v ≠ j + e * w := by
  intro h
  apply hij
  have hm := congrArg (fun a : ℕ => a % e) h
  simpa [Nat.add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hm

theorem anchor_265511 : Nat.Prime 265511 ∧ 225^2 < 265511 ∧
    265511 % 3 = 2 ∧ 265511 % 5 = 1 := by
  constructor <;> norm_num

theorem anchor_6423523 : Nat.Prime 6423523 ∧ 675^2 < 6423523 ∧
    6423523 % 5 = 3 ∧ 6423523 % 3 = 1 := by
  constructor <;> norm_num

theorem anchor_491 : Nat.Prime 491 ∧ 21^2 < 491 ∧
    491 % 3 = 2 ∧ 491 % 7 = 1 := by
  constructor <;> norm_num

theorem anchor_quartiles :
    6 * 2^8 < 4 * 21^2 ∧ 4 * 21^2 < 7 * 2^8 ∧
    6 * 2^15 < 4 * 225^2 ∧ 4 * 225^2 < 7 * 2^15 ∧
    6 * 2^18 < 4 * 675^2 ∧ 4 * 675^2 < 7 * 2^18 := by decide

end Yamamura.PositiveUpperCharacter
