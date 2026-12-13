module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-! A binary monomial certificate makes every nontrivial cyclotomic resultant
nonzero. The right Sylvester degree can drop in characteristic two. -/

@[expose] public section

namespace Yamamura.Research.BinaryMonomialResultant

open Polynomial

theorem resultant_ne_zero_of_binary_monomial (d m : ℕ) (hd : 1 < d) (A : ℤ[X])
    (hA : A.map (algebraMap ℤ (ZMod 2)) = X ^ m) :
    (cyclotomic d ℤ).resultant A ≠ 0 := by
  let f := cyclotomic d (ZMod 2)
  have hmon : f.Monic := cyclotomic.monic d (ZMod 2)
  have hdeg : (cyclotomic d ℤ).natDegree = f.natDegree := by
    simp only [f, natDegree_cyclotomic]
  have hm : m ≤ A.natDegree := by
    have h := Polynomial.natDegree_map_le (p := A) (f := algebraMap ℤ (ZMod 2))
    rw [hA, natDegree_X_pow] at h
    exact h
  have hpad : m + (A.natDegree - m) = A.natDegree := Nat.add_sub_of_le hm
  have hv : algebraMap ℤ (ZMod 2) ((cyclotomic d ℤ).resultant A) = 1 := by
    rw [← resultant_map_map, map_cyclotomic, hA, hdeg]
    change f.resultant (X ^ m) f.natDegree A.natDegree = 1
    calc
      _ = f.resultant (X ^ m) f.natDegree (m + (A.natDegree - m)) :=
        congrArg (fun j ↦ f.resultant (X ^ m) f.natDegree j) hpad.symm
      _ = 1 := by
        rw [resultant_add_right_deg f (X ^ m) f.natDegree m (A.natDegree - m) (by simp)]
        change f.leadingCoeff ^ (A.natDegree - m) *
          f.resultant (X ^ m) f.natDegree m = 1
        rw [hmon.leadingCoeff, one_pow, one_mul, resultant_X_pow_right _ _ _ le_rfl]
        simp only [show (-1 : ZMod 2) = 1 by decide, one_pow, one_mul, f,
          cyclotomic_coeff_zero (ZMod 2) hd]
  intro hz
  rw [hz, map_zero] at hv
  exact zero_ne_one hv

end Yamamura.Research.BinaryMonomialResultant

