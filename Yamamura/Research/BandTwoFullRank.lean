module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Yamamura.Research.BandTwoFullRank

theorem geometric_ratio {R : Type*} [CommRing R] (x : R) :
    (1+x)*(x^2-x+1)=1+x^3 := by ring

/-- Every non-exceptional prime factor of a cyclotomic ratio gives
an element with the prescribed order six at the last stage. -/
theorem sextic_order {R : Type*} [CommRing R] [IsDomain R] (x : R)
    (h2 : (2 : R) ≠ 0) (h3 : (3 : R) ≠ 0) (hx : x^2-x+1=0) :
    orderOf x = 6 := by
  have hneg : x^3 = -1 := by
    have hh := geometric_ratio x
    rw [hx, mul_zero] at hh
    linear_combination -hh
  have h6 : x^6 = 1 := by
    rw [show (6 : ℕ) = 3*2 by decide, pow_mul, hneg]
    ring
  have hn3 : x^3 ≠ 1 := by
    rw [hneg]
    intro h
    apply h2
    linear_combination -h
  have hn2 : x^2 ≠ 1 := by
    intro h
    have h' : x = -1 := by simpa [pow_succ, h] using hneg
    rw [h'] at hx
    apply h3
    linear_combination hx
  have hd := orderOf_dvd_of_pow_eq_one h6
  have hb := Nat.le_of_dvd (by decide : 0 < 6) hd
  interval_cases hh : orderOf x
  · norm_num [hh] at hd
  · exact (hn3 (orderOf_dvd_iff_pow_eq_one.mp (by simp [hh]))).elim
  · exact (hn2 (orderOf_dvd_iff_pow_eq_one.mp (by simp [hh]))).elim
  · exact (hn3 (orderOf_dvd_iff_pow_eq_one.mp (by simp [hh]))).elim
  · norm_num [hh] at hd
  · norm_num [hh] at hd
  · rfl

/-- From the second ratio onward, the power of two is 8 modulo 72. -/
theorem tower_limb (j : ℕ) : (2 : ZMod 72) ^ (3 ^ (j+1)) = 8 := by
  induction j with
  | zero => decide
  | succ k hk =>
      rw [show 3 ^ (k+1+1) = 3 ^ (k+1) * (3:ℕ) by rw [pow_succ], pow_mul, hk]
      decide

theorem nonthree_cofactor_mod24 (x d : ℕ) (hx : x % 72 = 8)
    (hd : 3*d+x=x*x+1) : d%24=19 := by
  have hsq : (x*x)%72=64 := by
    rw [Nat.mul_mod, hx]
  have hsum : (x*x+1)%72=65 := by
    rw [Nat.add_mod, hsq]
  have he : (3*d+x)%72=65 := hd ▸ hsum
  omega

end Yamamura.Research.BandTwoFullRank
