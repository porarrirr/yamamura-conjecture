module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.PowerFiberBound

open Polynomial

/-- Multiplication by a nonzero field element is a permutation. -/
public theorem nonzero_mul_bijective {F : Type*} [Field F] {a : F} (ha : a ≠ 0) :
    Function.Bijective fun x : F => a * x := by
  constructor
  · intro x y h
    exact mul_left_cancel₀ ha h
  · intro y
    exact ⟨a⁻¹ * y, mul_inv_cancel_left₀ ha y⟩

/-- The fiber of the power map `x ↦ x^k` has cardinality at most `k` in a finite field. -/
public theorem power_fiber_card_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (hk : 0 < k) (a : F) :
    (Finset.univ.filter fun x : F => x ^ k = a).card ≤ k := by
  classical
  let P : F[X] := X ^ k - C a
  have hP : P ≠ 0 := X_pow_sub_C_ne_zero hk a
  calc
    (Finset.univ.filter fun x : F => x ^ k = a).card ≤ P.natDegree := by
      apply Polynomial.card_le_degree_of_subset_roots
      intro z hz
      rw [Polynomial.mem_roots hP, IsRoot.def]
      have hz' : z ^ k = a := by
        simpa using hz
      simp [P, hz']
    _ = k := by
      simp [P]

end Yamamura.Research.PowerFiberBound
