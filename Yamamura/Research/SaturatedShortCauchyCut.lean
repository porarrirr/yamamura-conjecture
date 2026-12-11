module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.ZMod.Basic

public section

namespace Yamamura.Research.SaturatedShortCauchyCut

/-- The two localized minors force the very small linear obstruction. -/
theorem arithmetic_cut {F : Type*} [Field F] (m t : F)
    (ht : t ≠ 0) (htm : t - 1 ≠ 0) (htp : t + 1 ≠ 0)
    (h630 : (630 : F) ≠ 0)
    (hA : t * (t - 1) * (t + 1)^2 * (7*t+2) = 0)
    (hB : (t + 1) * (270*m+413*t^3+405*t^2-548*t-270) = 0) :
    3*m-1 = 0 := by
  have h₁ : 7*t+2 = 0 :=
    (mul_eq_zero.mp hA).resolve_left
      (mul_ne_zero (mul_ne_zero ht htm) (pow_ne_zero 2 htp))
  have h₂ : 270*m+413*t^3+405*t^2-548*t-270 = 0 :=
    (mul_eq_zero.mp hB).resolve_left htp
  have h₃ : (630 : F) * (3*m-1) = 0 := by
    linear_combination 7*h₂ - (7*(59*t^2+41*t-90))*h₁
  exact (mul_eq_zero.mp h₃).resolve_left h630

theorem short_boundary_small (m t p : ℕ) (hm : 1 ≤ m) (ht : m+2 ≤ t)
    (hp : t*(m+2)-m < p) :
    0 < 3*m-1 ∧ 3*m-1 < p := by
  have hmul : 3*m ≤ t*m := Nat.mul_le_mul_right m (by omega)
  rw [Nat.mul_add] at hp
  have htt : t*2 = 2*t := Nat.mul_comm _ _
  rw [htt] at hp
  omega

theorem short_boundary_not_zero (m t p : ℕ) (hm : 1 ≤ m) (ht : m+2 ≤ t)
    (hp : t*(m+2)-m < p) : (3*(m : ZMod p)-1 : ZMod p) ≠ 0 := by
  have h := short_boundary_small m t p hm ht hp
  have hle : 1 ≤ 3*m := by omega
  intro he
  have hcast : ((3*m-1 : ℕ) : ZMod p) = 0 := by
    push_cast [Nat.cast_sub hle]
    exact he
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp hcast
  exact (not_le.mpr h.2) (Nat.le_of_dvd h.1 hd)

/-- The complementary boundary increases the minimum odd digit by one. -/
theorem stronger_mixed_bound (t q r b : ℤ)
    (ht : 1 ≤ t) (h₁ : t-q+2 ≤ r) (h₂ : r < q)
    (hb : b = t*q+r) : t^2+4*t+1 ≤ 2*b := by
  have hq : 0 ≤ 2*q-t-3 := by omega
  have hh : 0 ≤ (t-1)*(2*q-t-3) := mul_nonneg (by omega) hq
  nlinarith

theorem anchor :
    120852057 % 254 = 127 ∧
    6 * (2:ℕ)^53 ≤ 4 * 120852057^2 ∧ 4 * 120852057^2 < 7 * (2:ℕ)^53 ∧
    10460 * (11177:ℕ)^3 ≤ 120852057^2 ∧ 120852057^2 < 10461 * (11177:ℕ)^3 ∧
    11177 % 127 = 1 ∧ 11177 % (127*127) ≠ 1 := by norm_num

end Yamamura.Research.SaturatedShortCauchyCut
