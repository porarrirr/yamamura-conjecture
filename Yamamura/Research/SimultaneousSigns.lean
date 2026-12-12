module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-! # Varying the Bézout functional at a nonscalar prime -/

public section

namespace Yamamura.Research.SimultaneousSigns

variable {ι : Type*} [Fintype ι]

/-- A nonzero minor allows a prescribed residue on f, while keeping the
normalization on e over the integers. We can also hold the value modulo M. -/
theorem prescribe (w e f : ι → ℤ) (hw : ∑ k, w k * e k = 1)
    (i j : ι) (M : ℤ) {p : ℕ} [Fact p.Prime]
    (hm : (M : ZMod p) ≠ 0)
    (hd : ((e i * f j - e j * f i : ℤ) : ZMod p) ≠ 0) (r : ZMod p) :
    ∃ v : ι → ℤ, (∑ k, v k * e k) = 1 ∧
      ((∑ k, v k * f k : ℤ) : ZMod p) = r ∧ M ∣ (∑ k, v k * f k) - ∑ k, w k * f k := by
  classical
  let D := e i * f j - e j * f i
  let a := ∑ k, w k * f k
  have hn : ((M * D : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_mul]
    exact mul_ne_zero hm hd
  obtain ⟨u, hu⟩ := ZMod.intCast_surjective ((r - (a : ZMod p)) / ((M * D : ℤ) : ZMod p))
  let v := fun k => w k + (if k = j then u * M * e i else 0) -
    (if k = i then u * M * e j else 0)
  have hv (x : ι → ℤ) : (∑ k, v k * x k) =
      (∑ k, w k * x k) + u * (M * (e i * x j - e j * x i)) := by
    simp [v, sub_mul, add_mul, ite_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  refine ⟨v, ?_, ?_, ?_⟩
  · rw [hv, hw, mul_comm (e i) (e j)]
    simp
  · rw [hv, Int.cast_add, Int.cast_mul, hu, div_mul_cancel₀ _ hn]
    change (a : ZMod p) + (r - (a : ZMod p)) = r
    exact add_sub_cancel _ _
  · rw [hv, add_sub_cancel_left]
    exact dvd_mul_of_dvd_right (dvd_mul_right M _) _

/-- If the chosen numerator is zero at a prime of odd Y-depth,
the discarded factor b of the Smith test cannot be square. -/
theorem bad_part {p Y b c : ℕ} {a : ℤ} (hp : p.Prime)
    (hy : Y ≠ 0) (ho : Odd (Y.factorization p))
    (ha : (a : ZMod p) = 0) (hs : Y = b * c) (hc : a.gcd c = 1) :
    ¬ IsSquare b := by
  have hn : ¬p ∣ c := by
    intro h
    have hd := Int.dvd_gcd ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha)
      (Int.natCast_dvd_natCast.mpr h)
    exact hp.not_dvd_one (hc ▸ hd)
  subst Y
  obtain ⟨hb, hc'⟩ := mul_ne_zero_iff.mp hy
  obtain ⟨k, hk⟩ := ho
  rintro ⟨x, rfl⟩
  have hx := (mul_ne_zero_iff.mp hb).1
  rw [Nat.factorization_mul hb hc', Nat.factorization_mul hx hx,
    Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hn] at hk
  omega

end Yamamura.Research.SimultaneousSigns
