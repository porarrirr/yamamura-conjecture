module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-! Algebraic constraints on square-resultant interpolation. -/

public section

namespace Yamamura.Research.SplitPairStationarity

open Polynomial Finset

/-- A norm from the top layer paired with its norm down the tower contributes
a square. Multiplying by a real-subfield factor and a cyclic quotient leaves
a square after taking all rational norms. -/
theorem paired_norm {ι K : Type*} [Field K] (s : Finset ι)
    (a b : ι → K) (d w : K) (hw : w ≠ 0) :
    (∏ i ∈ s, a i * b i ^ 2) * ((∏ i ∈ s, a i) * d ^ 2 * (w / w)) =
      ((∏ i ∈ s, a i * b i) * d) ^ 2 := by
  rw [div_self hw, mul_one, prod_mul_distrib, prod_mul_distrib, prod_pow]
  ring

/-- Two different evaluation points can forbid at most one common slope
parameter when making the linear factors pairwise nonproportional. -/
theorem distinct_slopes {K : Type*} [Field K] {x y a b t u : K}
    (hxy : x ≠ y) (ha : a ≠ 0)
    (ht : a * (1 + t * y) = b * (1 + t * x))
    (hu : a * (1 + u * y) = b * (1 + u * x)) : t = u := by
  by_contra htu
  have h : (t - u) * (a * y - b * x) = 0 := by
    calc
      _ = a * (1 + t * y) - a * (1 + u * y) -
          (b * (1 + t * x) - b * (1 + u * x)) := by ring
      _ = 0 := by rw [ht, hu, sub_self]
  have he := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr htu)
  have hab : a = b := by
    apply sub_eq_zero.mp
    calc
      a - b = a * (1 + t * y) - b * (1 + t * x) - t * (a * y - b * x) := by ring
      _ = 0 := by rw [ht, he, mul_zero, sub_self, sub_zero]
  subst b
  exact hxy (mul_left_cancel₀ ha (sub_eq_zero.mp he).symm)

/-- Arbitrary perturbations in the displayed pencil preserve both Taylor
jets up to order k-1 and the constant term. -/
theorem preserve_contacts {K : Type*} [Field K] (B : K[X]) (x y t u : K) (k : ℕ) :
    X * (X - C x) ^ k * (X - C y) ^ k ∣
      (B + X * (X - C x) ^ k * (X - C y) ^ k * (1 + C t * X) * C u) - B := by
  rw [add_sub_cancel_left]
  exact ⟨(1 + C t * X) * C u, mul_assoc _ _ _⟩

/-- Exact global stationarity is rigid. A difference of degree less than n
with zero constant term cannot have derivative divisible by a polynomial
of degree n-1 unless the difference is zero. -/
theorem global_rigidity {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {P A S : K[X]} (hn : 2 ≤ n) (hS : S.natDegree = n - 1)
    (hdeg : (P - A).natDegree < n) (hzero : P.coeff 0 = A.coeff 0)
    (hstat : S ∣ derivative P - derivative A) : P = A := by
  rw [← derivative_sub] at hstat
  have hlt : (derivative (P - A)).natDegree < S.natDegree := by
    have := natDegree_derivative_le (P - A)
    omega
  have hd := eq_zero_of_dvd_of_natDegree_lt hstat hlt
  have hc := eq_C_of_derivative_eq_zero hd
  rw [coeff_sub, hzero, sub_self, map_zero] at hc
  exact sub_eq_zero.mp hc

end Yamamura.Research.SplitPairStationarity
