module

public import Mathlib.NumberTheory.Pell
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Fundamental Pell solutions associated with the second-band integer -/

@[expose] public section

namespace Yamamura.Research.SeedPellUnit

open Pell

variable {D : ℤ}

private theorem x_recurrence (a : Solution₁ D) (k : ℕ) :
    (a ^ (k + 2)).x + (a ^ k).x = 2 * a.x * (a ^ (k + 1)).x := by
  have h : a ^ (k + 1) * a⁻¹ = a ^ k := by rw [pow_succ, mul_inv_cancel_right]
  calc
    _ = (a ^ (k + 1) * a).x + (a ^ (k + 1) * a⁻¹).x := by rw [h, pow_succ a (k+1)]
    _ = _ := by simp only [Solution₁.x_mul, Solution₁.x_inv, Solution₁.y_inv]; ring

/-- The quotient of the real-coordinate increments is integral and has the
parity of the exponent. This recurrence also applies when the base is even. -/
theorem x_power_increment (a : Solution₁ D) (k : ℕ) :
    ∃ t : ℤ, (a ^ k).x - 1 = (a.x - 1) * ((k : ℤ) + 2*t) := by
  induction k using Nat.twoStepInduction with
  | zero => exact ⟨0, by simp⟩
  | one => exact ⟨0, by simp⟩
  | more k h₀ h₁ =>
    obtain ⟨u, hu⟩ := h₀
    obtain ⟨v, hv⟩ := h₁
    refine ⟨2*a.x*v - u + (k+1)*(a.x-1) + 1, ?_⟩
    push_cast at hv ⊢
    linear_combination x_recurrence a k + 2*a.x*hv - hu

private theorem odd_divisor_of_two_pow {c : ℤ} {e : ℕ} (hc : 0 < c) (ho : Odd c)
    (hdiv : c ∣ (2 : ℤ)^e) : c = 1 := by
  lift c to ℕ using hc.le with c
  have hd : c ∣ (2 : ℕ)^e := by exact_mod_cast hdiv
  obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  cases j with
  | zero => simp
  | succ j =>
    obtain ⟨t, ht⟩ := ho
    rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat] at ht
    omega

/-- An x-coordinate of −1 modulo 3 excludes even powers when 3 divides
the radicand. A power of 2 for its predecessor excludes larger odd powers. -/
theorem fundamental_of_three_and_two {a : Solution₁ D} (hx : 1 < a.x) (hy : 0 < a.y)
    (hD : (D : ZMod 3) = 0) (h3 : (a.x : ZMod 3) = -1) {e : ℕ}
    (hpow : a.x - 1 = (2 : ℤ)^e) : IsFundamental a := by
  obtain ⟨b, hb⟩ := IsFundamental.exists_of_not_isSquare
    (Solution₁.d_pos_of_one_lt_x hx) (Solution₁.d_nonsquare_of_one_lt_x hx)
  obtain ⟨k, hk⟩ := hb.eq_pow_of_nonneg (by omega : 0 < a.x) hy.le
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [hk, hj, pow_add, Solution₁.x_mul] at h3
    push_cast at h3
    rw [hD, zero_mul, add_zero] at h3
    exact (show ∀ u : ZMod 3, u*u ≠ -1 by decide) _ h3 |>.elim
  · obtain ⟨t, ht⟩ := x_power_increment b k
    rw [← hk, hpow] at ht
    let c : ℤ := (k : ℤ) + 2*t
    have hc : 0 < c := by
      by_contra! h
      have hh := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb.1.le) h
      change (b.x - 1)*((k : ℤ) + 2*t) ≤ 0 at hh
      rw [← ht] at hh
      exact (by positivity : (0 : ℤ) < 2^e).not_ge hh
    have ho : Odd c := by
      use (j : ℤ) + t
      simp only [c, hj, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      ring
    have hdiv : c ∣ (2 : ℤ)^e := ⟨b.x-1, by simpa [c, mul_comm] using ht⟩
    have heq := odd_divisor_of_two_pow hc ho hdiv
    change (k : ℤ)+2*t = 1 at heq
    rw [heq, mul_one] at ht
    have hx' : a.x = b.x := by omega
    exact ⟨hx, hy, fun {_} hz => by simpa only [hx'] using hb.2.2 hz⟩

theorem seed_equation {d y : ℤ} {j : ℕ} (h : 3*d*y^2 = (2 : ℤ)^(2*j+1)+1) :
    ((2 : ℤ)^(2*j+2)+1)^2 - 6*d*((2 : ℤ)^(j+1)*y)^2 = 1 := by
  have he : ((2 : ℤ)^(j+1))^2 = (2 : ℤ)^(2*j+2) := by
    rw [← pow_mul, show (j+1)*2=2*j+2 by omega]
  have hs : (2 : ℤ)^(2*j+2) = (2 : ℤ)^(2*j+1)*2 := pow_succ 2 (2*j+1)
  rw [mul_pow, he, hs]
  linear_combination (norm := ring_nf) (-4*(2 : ℤ)^(2*j+1))*h

/-- At n=2j+1 this gives the minimal positive solution for the radicand
6d whenever 2^n+1=3 d y². No squarefreeness is needed here. -/
theorem seed_fundamental {d y : ℤ} {j : ℕ} (hy : 0 < y)
    (h : 3*d*y^2 = (2 : ℤ)^(2*j+1)+1) :
    IsFundamental (Solution₁.mk ((2 : ℤ)^(2*j+2)+1) (2^(j+1)*y) (seed_equation h)) := by
  apply fundamental_of_three_and_two (e := 2*j+2)
  · rw [Solution₁.x_mk]
    have : (0 : ℤ) < 2^(2*j+2) := by positivity
    omega
  · rw [Solution₁.y_mk]
    positivity
  · rw [Int.cast_mul, Int.cast_ofNat, show (6 : ZMod 3) = 0 by decide, zero_mul]
  · rw [Solution₁.x_mk, Int.cast_add, Int.cast_pow, Int.cast_ofNat, Int.cast_one,
      show 2*j+2 = 2*(j+1) by omega, pow_mul, show (2 : ZMod 3)^2 = 1 by decide, one_pow]
    decide
  · simp

/-- The same squareclass representative cannot occur at two different
odd indices, as minimal Pell solutions have a unique real coordinate. -/
theorem seed_index_injective {d y z : ℤ} {i j : ℕ} (hy : 0 < y) (hz : 0 < z)
    (hi : 3*d*y^2 = (2 : ℤ)^(2*i+1)+1) (hj : 3*d*z^2 = (2 : ℤ)^(2*j+1)+1) : i = j := by
  have he := congrArg Solution₁.x ((seed_fundamental hy hi).subsingleton (seed_fundamental hz hj))
  simp only [Solution₁.x_mk, add_left_inj] at he
  have he' : 2*i+2 = 2*j+2 := (pow_right_strictMono₀ (show (1 : ℤ) < 2 by decide)).injective he
  omega

/-- The representative 1 occurs only at the initial odd exponent n=1. -/
theorem seed_representative_ne_one {d y : ℤ} {j : ℕ} (hj : 0 < j) (hy : 0 < y)
    (h : 3*d*y^2 = (2 : ℤ)^(2*j+1)+1) : d ≠ 1 := by
  rintro rfl
  have := seed_index_injective hy (show 0 < (1 : ℤ) by decide) h
    (show 3*(1 : ℤ)*1^2 = 2^(2*0+1)+1 by norm_num)
  omega

end Yamamura.Research.SeedPellUnit
