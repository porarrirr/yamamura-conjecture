import Mathlib.Tactic.Ring

namespace Yamamura.Research.FixedReciprocalBound

/-- If the radix admits the factorization A * D, then the quotient obtained
from two truncated high products is a lower approximation, with an error
of at most two integer steps. This applies to precomputed reciprocal
reduction for a fixed modulus. -/
theorem bound {A D m x : ℕ} (hA : 0 < A) (hD : 0 < D)
    (hAm : A ≤ m) (hx : x < A * D) :
    let z := x / A
    let μ := (A * D) / m
    let q := z * μ / D
    q * m ≤ x ∧ x < q * m + 3 * m := by
  dsimp only
  let z := x / A
  let μ := (A * D) / m
  let q := z * μ / D
  change q*m ≤ x ∧ x < q*m+3*m
  have hm : 0 < m := hA.trans_le hAm
  have ha : x % A < m := (Nat.mod_lt x hA).trans_le hAm
  have hz : z < D := (Nat.div_lt_iff_lt_mul hA).mpr (by simpa [Nat.mul_comm] using hx)
  have hf : (A*D) % m < m := Nat.mod_lt _ hm
  have he : (z*μ) % D < D := Nat.mod_lt _ hD
  have hdx : D * x = D * (q*m) + (D*(x%A) + z*((A*D)%m) + m*((z*μ)%D)) := calc
    D*x = D*(A*z+x%A) := by rw [Nat.div_add_mod]
    _ = z*(A*D)+D*(x%A) := by ring
    _ = z*(m*μ+(A*D)%m)+D*(x%A) := by
      conv_rhs => rw [Nat.div_add_mod]
    _ = m*(z*μ)+D*(x%A)+z*((A*D)%m) := by ring
    _ = m*(D*q+(z*μ)%D)+D*(x%A)+z*((A*D)%m) := by
      conv_rhs => rw [Nat.div_add_mod]
    _ = _ := by ring
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hD
    rw [hdx]
    exact Nat.le_add_right _ _
  · apply Nat.lt_of_mul_lt_mul_left (a := D)
    rw [hdx, Nat.mul_add]
    apply Nat.add_lt_add_left
    have h1 := Nat.mul_lt_mul_of_pos_left ha hD
    have h2 := Nat.mul_lt_mul'' hz hf
    have h3 := Nat.mul_lt_mul_of_pos_left he hm
    calc
      _ < (D*m+D*m+m*D) := Nat.add_lt_add (Nat.add_lt_add h1 h2) h3
      _ = D*(3*m) := by ring

end Yamamura.Research.FixedReciprocalBound
