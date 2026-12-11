module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

public section

open scoped BigOperators

namespace Yamamura.Research.FullySplitTraceLift

/-- In a quotient basis whose first traces all equal k, there is no
need to enumerate any roots in order to take the trace. -/
theorem constant_basis_trace {R : Type*} [CommSemiring R] {s : ℕ}
    (coeff traces : Fin s → R) (k : R) (h : ∀ i, traces i = k) :
    (∑ i, coeff i * traces i) = k * ∑ i, coeff i := by
  simp only [h]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

/-- The two-binomial dissection boundary is exactly the harmonic midpoint. -/
theorem midpoint (k n p j : ℕ) (hk : 2 ≤ k) (hp : p = k*n+1) :
    2*k*j < p ↔ 2*j ≤ n := by
  rw [hp, show 2*k*j = k*(2*j) by ac_rfl]
  constructor
  · intro h
    by_contra hh
    have H := Nat.mul_le_mul_left k (show n+1 ≤ 2*j by omega)
    rw [Nat.mul_add, Nat.mul_one] at H
    omega
  · intro h
    have H := Nat.mul_le_mul_left k h
    omega

/-- The linear transform between the signed second trace and the prefix. -/
theorem prefix_recovery {R : Type*} [CommRing R] (left right : R) :
    2*(left-right)+2*(left+right) = 4*left := by ring

/-- The p³ trace modulus is exactly enough to make the p² quotient
unambiguous after dividing by p. -/
theorem trace_division (p a b : ℤ) (hp : p ≠ 0)
    (h : p^3 ∣ p*(a-b)) : p^2 ∣ a-b := by
  obtain ⟨t,ht⟩ := h
  use t
  apply mul_left_cancel₀ hp
  calc
    _ = p^3*t := ht
    _ = _ := by ring

/-- Second-digit correction keeps the first residue and explicitly
adds the divided angular digit. -/
theorem correction_digit {R : Type*} [CommRing R] (p f c : R) :
    p*f+p*c = p*(f+c) := by ring

/-- Below characteristic, a derivative and the constant coefficient
determine a polynomial. This is the rigidity used by B = −C(1−X). -/
theorem low_degree_eq_of_derivative {R : Type*} [Field R]
    (p : ℕ) [CharP R p] (A B : Polynomial R)
    (hA : A.natDegree < p) (hB : B.natDegree < p)
    (h : A.derivative = B.derivative) (h0 : A.coeff 0 = B.coeff 0) : A = B := by
  ext i
  cases i with
  | zero => exact h0
  | succ i =>
    by_cases hl : i+1 < p
    · have hp : ¬p ∣ i+1 := fun hd => (not_le_of_gt hl) (Nat.le_of_dvd (by omega) hd)
      have hne : ((i:ℕ):R)+1 ≠ 0 := by
        intro he
        apply hp
        exact (CharP.cast_eq_zero_iff R p (i+1)).mp (by simpa using he)
      have hh := congrArg (fun Q : Polynomial R => Q.coeff i) h
      rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative] at hh
      exact mul_right_cancel₀ hne hh
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < i+1),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree < i+1)]

/-- Homogeneous freedom of the pointwise logarithm/dilogarithm
Möbius equations, not of the polynomial differential equation. -/
def homogeneous {R : Type*} [Field R] (x : R) :=
    ((2*x-1)*(x+1)*(x-2))/x

theorem homogeneous_inv {R : Type*} [Field R] (x : R) (h : x ≠ 0) :
    homogeneous x⁻¹ = homogeneous x / x := by
  unfold homogeneous
  field_simp
  ring

theorem homogeneous_reflect {R : Type*} [Field R] (x : R)
    (h : x ≠ 0) (h1 : 1-x ≠ 0) :
    homogeneous (1-x) = -x * homogeneous x / (1-x) := by
  unfold homogeneous
  field_simp
  ring

theorem homogeneous_offset {R : Type*} [Field R] (x : R) (h1 : 1-x ≠ 0) :
    homogeneous (1-x) = -4-x+2*x^2 + 2/(1-x) := by
  unfold homogeneous
  field_simp
  ring

/-- Numerical residues are below their primes; the actual lifted digits
are delivered independently by the exact open arithmetic checker. -/
theorem shifted_digits :
    (24543+34366)%37447=21462 ∧ (14809+81)%37447=14890 ∧
      37447*21462=803687514 ∧ 37447*14890=557585830 := by decide

end Yamamura.Research.FullySplitTraceLift
