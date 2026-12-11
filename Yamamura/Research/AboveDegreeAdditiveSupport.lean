module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

public section

namespace Yamamura.Research.AboveDegreeAdditiveSupport

/-- Newton recurrence for the two-root power sum. -/
theorem sum_step {R : Type*} [CommRing R] (x y : R) (k : ℕ) :
    x ^ (k + 2) + y ^ (k + 2) =
      (x + y) * (x ^ (k + 1) + y ^ (k + 1)) -
        (x * y) * (x ^ k + y ^ k) := by
  simp only [pow_succ]
  ring

/-- Divided Newton recurrence for the reflected harmonic tail. -/
theorem diff_step {R : Type*} [CommRing R] (x y : R) (k : ℕ) :
    x ^ (k + 2) - y ^ (k + 2) =
      (x + y) * (x ^ (k + 1) - y ^ (k + 1)) -
        (x * y) * (x ^ k - y ^ k) := by
  simp only [pow_succ]
  ring

/-- If the first coordinate and the sum agree, then so does the second. -/
theorem pair_fibre {R : Type*} [CommRing R] [IsDomain R]
    {x y u v : R} (hs : x + y = u + v) (hp : x * y = u * v) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have h : (x - u) * (x - v) = 0 := by
    calc
      _ = x ^ 2 - x * (u + v) + u * v := by ring
      _ = 0 := by rw [← hs, ← hp]; ring
  rcases mul_eq_zero.mp h with h | h
  · have hx := sub_eq_zero.mp h
    exact Or.inl ⟨hx, add_left_cancel (hx ▸ hs)⟩
  · have hx := sub_eq_zero.mp h
    refine Or.inr ⟨hx, ?_⟩
    rw [hx, add_comm u v] at hs
    exact add_left_cancel hs

/-- The mixed direct/inverse gate descends by the product of the two
orientations; no choice of the reflected root is needed. -/
theorem mixed_norm {R : Type*} [CommRing R] (x y a b : R) (h : x + y = 1) :
    (a + b * x) * (a + b * y) = a ^ 2 + a * b + (x * y) * b ^ 2 := by
  calc
    _ = a ^ 2 + a * b * (x + y) + (x * y) * b ^ 2 := by ring
    _ = _ := by rw [h, mul_one]

/-- The second leading coefficient after eliminating the monic terms
of the torsion and stationarity gates. -/
theorem second_coefficient (m : ℚ) :
    -m ^ 2 + 2 * (m * (m - 1) / 2 + (m - 1) / 2 + 1 / 3) = -(1 / 3) := by
  ring

/-- Inversion cannot coincide with reflection in a group of odd order
where 2 is nonzero. -/
theorem no_inverse_reflection {K : Type*} [Field K] {x : K} {d : ℕ}
    (h₂ : (2 : K) ≠ 0) (hodd : Odd d) (ht : x ^ d = 1)
    (hs : x + x⁻¹ = 1) : False := by
  have hx : x ≠ 0 := by
    intro h
    simp [h] at hs
  have hs' := congrArg (fun t : K => x * t) hs
  simp only [mul_add, mul_inv_cancel₀ hx, mul_one] at hs'
  have hc : x ^ 3 = -1 := by
    calc
      _ = x * (x * x + 1 - x) + x * x - x := by ring
      _ = x * x - x := by rw [hs', sub_self, mul_zero, zero_add]
      _ = x * x - (x * x + 1) := congrArg (fun y : K => x * x - y) hs'.symm
      _ = -1 := by ring
  have h₃ : (x ^ 3) ^ d = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, ht, one_pow]
  rw [hc, hodd.neg_pow, one_pow] at h₃
  apply h₂
  calc
    (2 : K) = 1 + 1 := by ring
    _ = -1 + 1 := by rw [h₃]
    _ = 0 := by ring

end Yamamura.Research.AboveDegreeAdditiveSupport
