module

public import Yamamura.Research.OddSquareCriterion
public import Yamamura.Research.TruncatedLogConductorProduct
public import Mathlib.Data.Nat.Totient
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic

/-! # Odd contacts prescribed independently in a common second band

The arithmetic statement about the individual depths is a hypothesis here.
The paper supplies those depths and the supply of common leading digits. -/

@[expose] public section
namespace Yamamura.Research.PrescribedOddContacts

open Polynomial ClearedTruncatedLog TruncatedLogConductorProduct

/-- The constant term can include the full first two blocks and a Fermat quotient. -/
noncomputable def digit (p : ℕ) [Fact p.Prime] (b : ZMod p) (j : ℕ) : ZMod p :=
  b + ∑ i ∈ Finset.range j, 4 * (-2 : ZMod p) ^ (i + 1) / (i + 1 : ZMod p)

/-- Two adjacent second digits cannot both suppress the simple contact. -/
theorem adjacent {p : ℕ} [Fact p.Prime] (h5 : 5 ≤ p) (b : ZMod p)
    {j : ℕ} (hj : j + 1 < p) : digit p b j ≠ 0 ∨ digit p b (j+1) ≠ 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    exact fun h => Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
      ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have h4 : (4 : ZMod p) ≠ 0 := by
    change ((4 : ℕ) : ZMod p) ≠ 0
    exact fun h => Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
      ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hj' : (j + 1 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_succ]
    exact fun h => Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hj
      ((ZMod.natCast_eq_zero_iff _ _).mp h)
  by_cases h : digit p b j = 0
  · right
    unfold digit at h ⊢
    rw [Finset.sum_range_succ, ← add_assoc, h, zero_add]
    exact div_ne_zero (mul_ne_zero h4 (pow_ne_zero _ (neg_ne_zero.mpr h2))) hj'
  · exact Or.inl h

noncomputable def layer (n d : ℕ) : ℕ :=
  ((cyclotomic d ℤ).resultant (integralPoly n (denominator n))).natAbs

/-- On the nontrivial conductors only the tower over d contributes. This
form also handles ramification because the totients add up to its size. -/
theorem full_depth {n p d a : ℕ} (hd : 1 < d) (hdiv : d * p^a ∣ n) (hn : 0 < n)
    (hpos : ∀ e ∈ n.divisors.erase 1, layer n e ≠ 0)
    (htower : ∀ t ∈ (p^a).divisors,
      (layer n (d*t)).factorization p = Nat.totient t)
    (hout : ∀ e ∈ n.divisors.erase 1,
      (∀ t ∈ (p^a).divisors, d*t ≠ e) → (layer n e).factorization p = 0) :
    (conductorProduct n).natAbs.factorization p = p^a := by
  let S := (p^a).divisors.image (fun t => d*t)
  have hsub : S ⊆ n.divisors.erase 1 := by
    intro e he
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
    have ht0 := Nat.pos_of_mem_divisors ht
    have hle := Nat.le_mul_of_pos_right d ht0
    exact Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr
      ⟨dvd_trans (Nat.mul_dvd_mul_left d (Nat.dvd_of_mem_divisors ht)) hdiv, hn.ne'⟩⟩
  unfold conductorProduct
  rw [Int.natAbs_prod]
  change ((∏ e ∈ n.divisors.erase 1, layer n e).factorization p) = p^a
  rw [Nat.factorization_prod_apply hpos]
  have hr : (∑ e ∈ S, (layer n e).factorization p) =
      ∑ e ∈ n.divisors.erase 1, (layer n e).factorization p := by
    apply Finset.sum_subset hsub
    intro e he he'
    exact hout e he fun t ht h => he' (Finset.mem_image.mpr ⟨t, ht, h⟩)
  rw [← hr]
  unfold S
  rw [Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) h)]
  exact (Finset.sum_congr rfl htower).trans (Nat.sum_totient _)

/-- A single selected row suffices even when p divides the root m. -/
theorem symmetric {m p d a : ℕ} (hm : 3 ≤ m) (ho : Odd m) (hp : Odd p)
    (hd : 1 < d) (hdiv : d * p^a ∣ m^2)
    (hpos : ∀ e ∈ (m^2).divisors.erase 1, layer (m^2) e ≠ 0)
    (htower : ∀ t ∈ (p^a).divisors,
      (layer (m^2) (d*t)).factorization p = Nat.totient t)
    (hout : ∀ e ∈ (m^2).divisors.erase 1,
      (∀ t ∈ (p^a).divisors, d*t ≠ e) → (layer (m^2) e).factorization p = 0) :
    Nonempty ((truncatedLog (m^2)).Gal ≃* Equiv.Perm (Fin (m^2))) := by
  apply (OddSquare.galois_iff hm).mpr
  apply discr_not_isSquare_of_odd_conductorProduct (p := p) (pow_two m) ho
  rw [full_depth hd hdiv (pow_pos (by omega) 2) hpos htower hout]
  exact hp.pow

end Yamamura.Research.PrescribedOddContacts
