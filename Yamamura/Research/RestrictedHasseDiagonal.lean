module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

@[expose] public section

namespace Yamamura.Research.RestrictedHasseDiagonal

/-- The off-support product disappears against a square supported
determinant, even when the support modulus is not squarefree. -/
theorem even_supported_det (t v : ℤ) (u : ℕ) (ht : t.gcd u = 1) :
    jacobiSym t (u ^ 2) * jacobiSym v u = jacobiSym v u := by
  rw [jacobiSym.pow_right, jacobiSym.sq_one ht, one_mul]

/-- Over an even determinant, the count of negative unit characters
contributes this same dyadic parity. -/
theorem even_count_choose_two_parity (k : ℕ) :
    ((2*k)*(2*k-1)/2) % 2 = k % 2 := by
  rcases eq_or_ne k 0 with hk | hk
  · simp [hk]
  · have h : 0 < k := Nat.pos_of_ne_zero hk
    have ht : 2*k-1 = 2*(k-1)+1 := by omega
    rw [ht]
    have he : (2*k)*(2*(k-1)+1) = (k*(2*(k-1)+1))*2 := by ring
    rw [he, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    simp [Nat.mul_mod]

/-- The left pair of adjacent Christoffel rank-one factors. -/
theorem opposite_rank_one_factors (n i a b : ℤ)
    (h : (i + 1) * b = (n - 1 - i) * a) :
    (i + 1) * (1 + b) + (n - 1 - i) * (1 - a) = n := by
  linear_combination h

/-- Whenever the integer binomial recurrence above is supplied, a
common divisor of these rank-one factors must divide the degree. -/
theorem common_divisor_dvd_degree (n i a b p : ℤ)
    (h : (i + 1) * b = (n - 1 - i) * a)
    (ha : p ∣ 1 - a) (hb : p ∣ 1 + b) : p ∣ n := by
  rw [← opposite_rank_one_factors n i a b h]
  exact dvd_add (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_right ha _)

/-- Two consecutive zeros would force the preceding coefficient zero
in the nondegenerate Geronimus recurrence. -/
theorem consecutive_zero_descends {K : Type*} [Field K] (a b x y z : K)
    (hb : b ≠ 0) (h : z = a * y - b * x) (hy : y = 0) (hz : z = 0) : x = 0 := by
  rw [hy, hz, mul_zero, zero_sub] at h
  have he : -(b * x) = 0 := h.symm
  exact (mul_eq_zero.mp (neg_eq_zero.mp he)).resolve_left hb

end Yamamura.Research.RestrictedHasseDiagonal
