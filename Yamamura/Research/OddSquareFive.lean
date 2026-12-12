module

public import Yamamura.Research.OddSquareCriterion
import all Yamamura.Research.SecondBandCoefficients
import all Yamamura.Research.BandResultants
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.IntervalCases

/-! # The third band at 7 for degree 25 -/

public section
namespace Yamamura.Research.OddSquare

open Polynomial

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private noncomputable def H : (ZMod 7)[X] :=
  X + C (2 : ZMod 7)⁻¹ * X ^ 2 + C (3 : ZMod 7)⁻¹ * X ^ 3

private theorem reduced :
    (bandIntegral 25 (bandLCM 25)).map (Int.castRingHom (ZMod 7)) = C 5 * H ^ 7 := by
  have hL : bandLCM 25 = 26771144400 := by decide +kernel
  let a (i : ℕ) : ZMod 7 := ((26771144400 / (i+1) : ℕ) : ZMod 7)
  have hsum : (∑ i ∈ Finset.range 25, C (a i) * X^(i+1)) =
      ∑ i ∈ ({6,13,20} : Finset ℕ), C (a i) * X^(i+1) := by
    symm
    apply Finset.sum_subset (by decide)
    intro i hi hnot
    have hlim := Finset.mem_range.mp hi
    have hz : a i = 0 := by
      interval_cases i <;> first | contradiction | decide
    rw [hz, C_0, zero_mul]
  rw [hL]
  simp only [bandIntegral, Polynomial.map_add, Polynomial.map_C, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  simp only [map_natCast]
  change C ((26771144400 : ℕ) : ZMod 7) + (∑ i ∈ Finset.range 25, C (a i) * X^(i+1)) = _
  rw [show ((26771144400 : ℕ) : ZMod 7) = 0 by decide, C_0, zero_add, hsum,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    show a 6 = 5 by decide, show a 13 = 5 * (4 : ZMod 7) ^ 7 by decide,
    show a 20 = 5 * (5 : ZMod 7) ^ 7 by decide]
  have h2 : (2 : ZMod 7)⁻¹ = 4 := inv_eq_of_mul_eq_one_right (by decide)
  have h3 : (3 : ZMod 7)⁻¹ = 5 := inv_eq_of_mul_eq_one_right (by decide)
  simp only [H, h2, h3, add_pow_char _ _ 7, mul_pow, C_mul, C_pow]
  ring

/-- The leading second-band residue vanishes at 11. At 7 the third band
has resultant 3, even after accounting for all scalar factors. -/
theorem five : ¬ IsSquare (truncatedLog (5^2)).discr := by
  refine from_integral (j := 12) rfl (by decide) ?_
  let f := Int.castRingHom (ZMod 7)
  let G := geomPoly (ZMod 7) 25
  have hmap : (bandGeom ℤ 12).map f = G := by
    simp [G, geomPoly, f, bandGeom, Polynomial.map_sum]
  have ht : G.coeff 24 = 1 := by
    change (∑ i ∈ Finset.range (24+1), (X : (ZMod 7)[X])^i).coeff 24 = 1
    rw [Finset.sum_range_succ, coeff_add, coeff_X_pow, ite_eq_left rfl, finsetSum_coeff]
    suffices (∑ i ∈ Finset.range 24, ((X : (ZMod 7)[X])^i).coeff 24) = 0 by rw [this, zero_add]
    exact Finset.sum_eq_zero fun i hi => by
      rw [coeff_X_pow, ite_eq_right (ne_of_gt (Finset.mem_range.mp hi))]
  have hd : (H ^ 7).natDegree ≤ 21 := by
    have hh : H.natDegree ≤ 3 := by
      unfold H
      compute_degree
    rw [natDegree_pow]
    omega
  have hval : G.resultant (H ^ 7) 24 21 = 3 := by
    have h := band3_frobenius_resultant (F := ZMod 7) (by decide) (by decide) (by decide)
      (by decide : Odd 25) 7
    refine h.trans ?_
    rw [show lucas3 25 = 60538324016817 by rfl,
      show (6 : ZMod 7)⁻¹ = 6 from inv_eq_of_mul_eq_one_right (by decide),
      show (11 : ZMod 7)⁻¹ = 2 from inv_eq_of_mul_eq_one_right (by decide)]
    decide
  intro hs
  have h := hs.map f
  change IsSquare (f ((bandGeom ℤ 12).resultant (bandIntegral 25 (bandLCM 25)) 24 25)) at h
  rw [← resultant_map_map, hmap, show f = Int.castRingHom (ZMod 7) by rfl, reduced,
    resultant_C_mul_right, show 25 = 21+4 by rfl,
    resultant_add_right_deg _ _ _ _ _ hd, ht, one_pow, one_mul, hval,
    show (5 : ZMod 7)^24 = 1 by decide, one_mul] at h
  exact band3_cert_n25_p7.2 h

end Yamamura.Research.OddSquare
