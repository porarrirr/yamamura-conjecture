import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Padics.Hensel

namespace Yamamura.Research.ShallowCofactorResultant

/-- The complete tame block vanishes after reduction. -/
theorem tame_block {R : Type*} [Field R] (z : R) (m : ℕ)
    (hm : z ^ m = 1) (hz : z ≠ 1) : ∑ i ∈ Finset.range m, z ^ i = 0 := by
  have h := geom_sum_mul z m
  rw [hm, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hz)

/-- Zero-order reduction of integral reciprocal denominators. -/
theorem inverse_same_residue {R : Type*} [CommRing R] {a b i j : R}
    (ha : a*i=1) (hb : b*j=1) (h : a=b) : i=j := by
  calc
    i = (b*j)*i := by rw [hb, one_mul]
    _ = (a*i)*j := by rw [h]; ring
    _ = j := by rw [ha, one_mul]

open Polynomial

/-- The product of the normalized fibre comparisons lies in this
principal unit subgroup. This is the squareclass transfer step. -/
theorem principal_unit_square {p : ℕ} [Fact p.Prime] (hp : Odd p)
    (u : ℤ_[p]) (hu : ‖u - 1‖ < 1) : ∃ z : ℤ_[p], z ^ 2 = u := by
  let F : Polynomial ℤ_[p] := X ^ 2 - C u
  have hv (z : ℤ_[p]) : F.aeval z = z ^ 2 - u := by simp [F]
  have hd : F.derivative.aeval (1 : ℤ_[p]) = 2 := by
    simp [F, derivative_pow]
  have ht : ‖(2 : ℤ_[p])‖ = 1 :=
    PadicInt.norm_natCast_eq_one_iff.mpr hp.coprime_two_right
  have hin : ‖F.aeval (1 : ℤ_[p])‖ < ‖F.derivative.aeval (1 : ℤ_[p])‖ ^ 2 := by
    rw [hv, hd, ht, one_pow, one_pow, norm_sub_rev]
    exact hu
  obtain ⟨z, hz, _⟩ := hensels_lemma hin
  exact ⟨z, sub_eq_zero.mp ((hv z).symm.trans hz)⟩

theorem principal_unit_mul {p : ℕ} [Fact p.Prime] {x y : ℤ_[p]}
    (hx : ‖x - 1‖ < 1) (hy : ‖y - 1‖ < 1) : ‖x*y - 1‖ < 1 := by
  have hr : ‖x*(y-1)‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one x)).trans_lt hy
  rw [show x*y-1 = x*(y-1)+(x-1) by ring]
  exact (PadicInt.nonarchimedean _ _).trans_lt (max_lt hr hx)

theorem principal_unit_prod {p : ℕ} [Fact p.Prime] {ι : Type*}
    (f : ι → ℤ_[p]) (s : Finset ι) (hf : ∀ i ∈ s, ‖f i - 1‖ < 1) :
    ‖s.prod f - 1‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact principal_unit_mul (hf a (Finset.mem_insert_self _ _))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

/-- Odd multiplicity for nonidentity comparators, even multiplicity at 1. -/
theorem square_ratio_from_comparators {p : ℕ} [Fact p.Prime] (hp : Odd p)
    (c b u : ℤ_[p]) (k : ℕ) (hu : ‖u - 1‖ < 1) :
    ∃ w : ℤ_[p], c^(2*k+1) * b^(2*k) * u = c * w^2 := by
  obtain ⟨z,hz⟩ := principal_unit_square hp u hu
  refine ⟨c^k*b^k*z,?_⟩
  rw [← hz, pow_succ, two_mul, pow_add, pow_add]
  ring

end Yamamura.Research.ShallowCofactorResultant
