module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Ring.Hom.Defs

@[expose] public section

open scoped BigOperators

namespace Yamamura.Research.CubicMarkTraceScreen

/-- Taking any power moment over points at which the polynomial vanishes gives zero. -/
theorem shifted_moment_zero {K I : Type*} [CommSemiring K]
    (H : Finset I) (J : Finset ℕ) (a : ℕ → K) (z : I → K) (s : ℕ)
    (hz : ∀ i ∈ H, ∑ j ∈ J, a j * z i ^ j = 0) :
    ∑ j ∈ J, a j * (∑ i ∈ H, z i ^ (s + j)) = 0 := by
  simp only [pow_add, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i hi
  calc
    ∑ j ∈ J, a j * (z i ^ s * z i ^ j) =
        z i ^ s * (∑ j ∈ J, a j * z i ^ j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_left_comm]
    _ = 0 := by rw [hz i hi, mul_zero]

/-- An endomorphism fixing the coefficients sends every root to another root. -/
theorem map_poly_zero {K : Type*} [CommSemiring K]
    (f : K →+* K) (J : Finset ℕ) (a : ℕ → K) {z : K}
    (hf : ∀ j ∈ J, f (a j) = a j)
    (hz : ∑ j ∈ J, a j * z ^ j = 0) :
    ∑ j ∈ J, a j * f z ^ j = 0 := by
  have hm := congrArg f hz
  simp only [map_sum, map_mul, map_pow, map_zero] at hm
  rw [← hm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hf j hj]

/-- If any indexed factor vanishes, its finite product cannot be nonzero. -/
theorem norm_zero_of_branch_zero {K I : Type*} [CommSemiring K]
    (H : Finset I) (z : I → K) {i : I} (hi : i ∈ H) (hz : z i = 0) :
    ∏ j ∈ H, z j = 0 := by
  classical
  rw [← Finset.mul_prod_erase _ _ hi, hz, zero_mul]


/-- A zero in two different cubic labels gives a zero determinant and pencil derivative. -/
theorem cubic_pencil_two_zeros {K : Type*} [CommSemiring K] (a b c : K)
    (h : (a = 0 ∧ b = 0) ∨ (b = 0 ∧ c = 0) ∨ (c = 0 ∧ a = 0)) :
    a*b*c = 0 ∧ a*b + b*c + c*a = 0 := by
  rcases h with h | h | h <;> simp [h.1, h.2]

/-- A marked row cannot be odd with all three valuation parities zero. -/
theorem marked_row_nonzero (a b c u v w : ℕ)
    (h : (a*u + b*v + c*w) % 2 = 1) (hb : b % 2 = 0) (hc : c % 2 = 0) :
    a % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha
  · have ha' : (a*u) % 2 = 0 := by rw [Nat.mul_mod, ha, Nat.zero_mul, Nat.zero_mod]
    have hb' : (b*v) % 2 = 0 := by rw [Nat.mul_mod, hb, Nat.zero_mul, Nat.zero_mod]
    have hc' : (c*w) % 2 = 0 := by rw [Nat.mul_mod, hc, Nat.zero_mul, Nat.zero_mod]
    have hab : (a*u + b*v) % 2 = 0 := by
      rw [Nat.add_mod,ha',hb']
    rw [Nat.add_mod,hab,hc'] at h
    contradiction
  · exact ha

end Yamamura.Research.CubicMarkTraceScreen
