module

public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

open Polynomial

namespace Yamamura.Research.UnbalancedCMPhase

/-- One disjoint-shift prime proves injectivity of the two short
coefficient blocks in a monic power-basis quotient. -/
theorem disjoint_polynomial_blocks {R : Type*} [CommRing R] [Nontrivial R]
    (P u v : R[X]) (k t : ℕ) (hP : P.Monic) (hu : u.natDegree < k)
    (hv : v.natDegree < k) (ht : k ≤ t) (htop : t + k ≤ P.natDegree)
    (hdvd : P ∣ u + X ^ t * v) : u = 0 ∧ v = 0 := by
  have hsh : (X ^ t * v).natDegree < P.natDegree := by
    by_cases h : v = 0
    · rw [h, mul_zero, natDegree_zero]
      omega
    · rw [natDegree_X_pow_mul t h]
      omega
  have hsum : (u + X ^ t * v).natDegree < P.natDegree := by
    exact (natDegree_add_le _ _).trans_lt (max_lt_iff.mpr ⟨by omega, hsh⟩)
  have hz : u + X ^ t * v = 0 := by
    by_contra hne
    exact (not_lt_of_ge (hP.natDegree_le_of_dvd hne hdvd)) hsum
  have hv0 : v = 0 := by
    ext i
    have hu0 : u.coeff (i + t) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hc := congrArg (fun f : R[X] => f.coeff (i+t)) hz
    simpa [coeff_add, hu0, coeff_X_pow_mul] using hc
  exact ⟨by simpa [hv0] using hz, hv0⟩

/-- Rotating by the inverse of one residue phase leaves disjoint
ordinary blocks with relative exponent twice the original phase. -/
theorem phase_rotation {R : Type*} [CommRing R] (x y a b : R) (j : ℕ)
    (hx : x * y = 1) :
    x ^ j * (a * x ^ j + b * y ^ j) = a * x ^ (2*j) + b := by
  have h : x ^ j * y ^ j = 1 := by rw [← mul_pow, hx, one_pow]
  calc
    _ = a * (x ^ j * x ^ j) + b * (x ^ j * y ^ j) := by ring
    _ = a * x ^ (2*j) + b := by rw [← pow_add, show j+j = 2*j by omega, h, mul_one]

/-- The larger retained prime power has totient fraction at least 2/3;
with two distinct odd primes, the fully supported mass contributes
a uniform positive constant. -/
theorem two_prime_mass_constant {u v w : ℝ}
    (hu : 2 / 3 ≤ u) (hv : 8 / 9 ≤ v) (hw : 24 / 25 ≤ w) :
    (8 : ℝ) / 225 ≤ u * v * w / 16 := by
  have hv0 : 0 ≤ v := by linarith
  have hw0 : 0 ≤ w := by linarith
  have h1 : (2 : ℝ) / 3 * (8 / 9) ≤ u * v :=
    mul_le_mul hu hv (by norm_num) (by linarith)
  have h2 : (2 : ℝ) / 3 * (8 / 9) * (24 / 25) ≤ u * v * w :=
    mul_le_mul h1 hw (by norm_num) (mul_nonneg (by linarith) hv0)
  linarith


/-- The largest-prime factor can compensate one other coordinate's
entire lcm lifting loss. -/
theorem lift_component_compensation {p a v C : ℕ} (hp : 0 < p)
    (h : p ^ v ≤ C) : p ^ a ≤ p ^ (a-v) * C := by
  by_cases hv : v ≤ a
  · calc
      p ^ a = p ^ ((a-v)+v) := by rw [Nat.sub_add_cancel hv]
      _ = p ^ (a-v) * p ^ v := by rw [pow_add]
      _ ≤ p ^ (a-v) * C := Nat.mul_le_mul_left _ h
  · have hs : a ≤ v := by omega
    have hd : a-v = 0 := by omega
    rw [hd, pow_zero, one_mul]
    exact (pow_le_pow_right₀ (by omega : 1 ≤ p) hs).trans h

end Yamamura.Research.UnbalancedCMPhase
