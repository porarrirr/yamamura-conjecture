module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic.Ring

public section

namespace Yamamura.Research.RealHalfPacketNorm

/-- Symmetric Laurent mode. -/
def mode {K : Type*} [Field K] (x : K) (j : ℤ) := x ^ j + x ^ (-j)

/-- The two convolutions of paired periodic coefficients. -/
theorem mode_mul {K : Type*} [Field K] {x : K} (hx : x ≠ 0) (i j : ℤ) :
    mode x i * mode x j = mode x (i+j) + mode x (i-j) := by
  simp only [mode, sub_eq_add_neg, neg_add_rev, neg_neg, zpow_add₀ hx]
  ring

/-- Wrapping an exponent to the reciprocal half preserves its mode. -/
theorem mode_wrap {K : Type*} [Field K] {x : K} (hx : x ≠ 0)
    {d : ℤ} (hd : x ^ d = 1) (i : ℤ) :
    mode x (d-i) = mode x i := by
  have hneg : x ^ (-d) = 1 := by rw [zpow_neg, hd, inv_one]
  simp only [mode, sub_eq_add_neg, neg_add_rev, neg_neg, zpow_add₀ hx,
    hd, hneg, one_mul, mul_one, add_comm]

/-- The tagged scalar has an explicit inverse over every odd modulus. -/
theorem inv_two_nat_relation (Q : ℕ) (h : Q % 2 = 1) :
    2 * ((Q + 1) / 2) = Q+1 := by omega

/-- The real contraction is fixed by an involutive multiplicative map. -/
theorem conjugate_product_fixed {R : Type*} [CommMonoid R] (s : R →* R)
    (h : ∀ x, s (s x) = x) (a : R) :
    s (a * s a) = a * s a := by
  rw [map_mul, h, mul_comm]

/-- Multiplying two tagged lifts adds their powers of the unit two. -/
theorem tagged_mul {R : Type*} [CommSemiring R] (a b : R) (e f : ℕ) :
    ((2:R)^e*a)*((2:R)^f*b) = (2:R)^(e+f)*(a*b) := by
  rw [pow_add]
  ring

/-- A centered CRT lift is unique once twice the size bound
is strictly below the product of auxiliary moduli. -/
theorem centered_mod_unique (m a b : ℤ) (hm : 0<m)
    (ha : 2 * |a| < m) (hb : 2 * |b| < m)
    (h : m ∣ a - b) : a = b := by
  by_contra hne
  obtain ⟨k,hk⟩ := h
  have hkn : k ≠ 0 := by
    intro hz
    apply hne
    rw [hz,mul_zero] at hk
    exact sub_eq_zero.mp hk
  have hp : 1 ≤ |k| := by
    have := abs_pos.mpr hkn
    omega
  have hl : m ≤ |a-b| := by
    rw [hk,abs_mul,abs_of_pos hm]
    simpa using (mul_le_mul_of_nonneg_left hp (le_of_lt hm))
  have ht := abs_sub a b
  omega

end Yamamura.Research.RealHalfPacketNorm
