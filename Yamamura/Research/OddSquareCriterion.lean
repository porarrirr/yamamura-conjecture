module

public import Yamamura.Research.OddSquareGalois
public import Yamamura.Research.DyadicDiscriminantMod8
public import Yamamura.Research.SecondBandCoefficients
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-! # A single certificate for a square degree and its prime-power multiples -/

@[expose] public section
namespace Yamamura.Research.OddSquare

open Polynomial DyadicDiscriminantMod8

def ThirdQuarter (m : ℕ) : Prop :=
  m ^ 2 / 2 ^ (Nat.log 2 (m ^ 2) - 2) = 6

theorem outside {m : ℕ} (hm : 3 ≤ m) (ho : m % 2 = 1) (h : ¬ ThirdQuarter m) :
    ¬ IsSquare (truncatedLog (m ^ 2)).discr :=
  not_isSquare_discr_of_odd_square_three_quarters hm ho h

theorem from_integral {m j : ℕ} (hj : m^2 = 2*j+1) (hev : Even j)
    (hr : ¬ IsSquare ((bandGeom ℤ j).resultant (bandIntegral (2*j+1) (bandLCM (2*j+1)))
      (2*j) (2*j+1))) : ¬ IsSquare (truncatedLog (m^2)).discr := by
  rw [hj]
  refine truncatedLog_square_discr_not_isSquare hj hev (natDegree_truncatedLog (by omega))
    (leadingCoeff_truncatedLog (by omega)) ?_ hr
  rw [derivative_truncatedLog]
  simp [Q, bandGeom, Polynomial.map_sum]

/-- We retain the witness prime even when it divides the square root. -/
def Detects (m p : ℕ) : Prop :=
  p.Prime ∧ 5 ≤ p ∧ (∃ e : ℕ, 0 < e ∧ 2*p^e ≤ m^2 ∧ m^2 < 3*p^e) ∧
    ¬ IsSquare (3 * (2^(m^2)+1) : ZMod p)

theorem Detects.nonsquare {m p : ℕ} (h : Detects m p) (ho : m % 2 = 1) :
    ¬ IsSquare (truncatedLog (m^2)).discr := by
  obtain ⟨hp, h5, ⟨e, he, hl, hu⟩, hns⟩ := h
  let : Fact p.Prime := ⟨hp⟩
  have h3 : (3 : ZMod p) ≠ 0 := by
    change ((3 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  let t := m/2
  have ht : m = 2*t+1 := by unfold t; omega
  have hj : m^2 = 2*(2*(t*(t+1)))+1 := by rw [ht]; ring
  refine from_integral hj (even_two_mul _) ?_
  rw [hj] at hl hu hns
  apply secondBandLCM_resultant_not_isSquare he (by omega) hl hu h3
  rintro ⟨y, hy⟩
  apply hns
  refine ⟨3*y, ?_⟩
  rw [(div_eq_iff h3).mp hy]
  ring

theorem Detects.inflate {m p : ℕ} (h : Detects m p) (a : ℕ) :
    Detects (m*p^a) p := by
  obtain ⟨hp, h5, ⟨e, he, hl, hu⟩, hns⟩ := h
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨hp, h5, ⟨e+a*2, by omega, ?_, ?_⟩, ?_⟩
  · rw [mul_pow, pow_add, ← mul_assoc, ← pow_mul]
    exact Nat.mul_le_mul_right _ hl
  · rw [mul_pow, pow_add, ← mul_assoc, ← pow_mul]
    exact Nat.mul_lt_mul_of_pos_right hu (pow_pos hp.pos _)
  · rw [mul_pow, ← pow_mul, pow_mul (2 : ZMod p), ZMod.pow_card_pow]
    exact hns

theorem Detects.tower {m p : ℕ} (h : Detects m p) (ho : m % 2 = 1) (a : ℕ) :
    ¬ IsSquare (truncatedLog ((m*p^a)^2)).discr ∧
    Nonempty ((truncatedLog ((m*p^a)^2)).Gal ≃* Equiv.Perm (Fin ((m*p^a)^2))) := by
  have hp := h.1.odd_of_ne_two (by have := h.2.1; omega)
  have hm : Odd m := Nat.odd_iff.mpr ho
  have ha := h.inflate a
  have hd := ha.nonsquare (Nat.odd_iff.mp (hm.mul hp.pow))
  obtain ⟨e, he, hl, _⟩ := ha.2.2.1
  have hge := Nat.pow_le_pow_right h.1.pos he
  rw [pow_one] at hge
  have hmin : 3 ≤ m*p^a := by
    by_contra! hlt
    have := Nat.pow_le_pow_left (show m*p^a ≤ 2 by omega) 2
    have := h.2.1
    omega
  exact ⟨hd, (galois_iff hmin).mpr hd⟩

end Yamamura.Research.OddSquare
