module

public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

/-! Integer spacing for two squarefree-kernel classes in a common prime band. -/

namespace Yamamura.Research.KernelBandSpacing

/-- Consecutive values of D times a square are far apart once the smaller
value reaches N². The proof uses no squarefreeness assumption. -/
public theorem scaled_square_gap {D N H u v : ℕ}
    (hD : H ^ 2 ≤ D) (hN : N ^ 2 ≤ D * u ^ 2) (huv : u < v) :
    2 * H * N ≤ D * v ^ 2 - D * u ^ 2 := by
  have hprod : (H * N) ^ 2 ≤ (D * u) ^ 2 := by
    calc
      _ = H ^ 2 * N ^ 2 := mul_pow _ _ _
      _ ≤ D * (D * u ^ 2) := Nat.mul_le_mul hD hN
      _ = _ := by ring
  have hlin : H * N ≤ D * u := by
    by_contra! h
    exact hprod.not_gt (Nat.pow_lt_pow_left h (by decide))
  have hs : D * (u + 1) ^ 2 ≤ D * v ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left huv 2)
  apply Nat.le_sub_of_add_le
  nlinarith

/-- One side of the ratio comparison. Only the first gap needs a bound. -/
public theorem ratio_le {d e a b c f N H : ℕ}
    (hD : H ^ 2 ≤ d * e)
    (ha : N ≤ d * a ^ 2) (hc : N ≤ d * c ^ 2)
    (hupper : d * c ^ 2 < 2 * N)
    (hf : d * c ^ 2 ≤ e * f ^ 2)
    (hgap : e * b ^ 2 ≤ d * a ^ 2 + H) :
    (d * c ^ 2) * (e * b ^ 2) ≤ (d * a ^ 2) * (e * f ^ 2) := by
  by_contra! h
  have hlow : N ^ 2 ≤ d * e * (a * f) ^ 2 := by
    calc
      _ = N * N := sq N
      _ ≤ (d * a ^ 2) * (e * f ^ 2) := Nat.mul_le_mul ha (hc.trans hf)
      _ = _ := by ring
  have hcross : d * e * (a * f) ^ 2 < d * e * (c * b) ^ 2 := by
    convert h using 1 <;> ring
  have hlt : a * f < c * b := by
    by_contra! hle
    exact hcross.not_ge (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 2))
  have hsep := Nat.add_le_of_le_sub hcross.le (scaled_square_gap hD hlow hlt)
  have hright := Nat.mul_le_mul_left (d * c ^ 2) hgap
  have hleft := Nat.mul_le_mul_left (d * a ^ 2) hf
  rcases Nat.eq_zero_or_pos H with hzero | hpos
  · subst H
    nlinarith
  · have hsmall := Nat.mul_lt_mul_of_pos_right hupper hpos
    nlinarith

/-- A fixed positive gap determines at most one starting degree in this
block for a given ordered pair of kernels. -/
public theorem fixed_gap_unique {d e a b c f N H h : ℕ}
    (hD : H ^ 2 ≤ d * e) (hpos : 0 < h) (hsmall : h ≤ H)
    (ha : N ≤ d * a ^ 2) (ha' : d * a ^ 2 < 2 * N)
    (hc : N ≤ d * c ^ 2) (hc' : d * c ^ 2 < 2 * N)
    (hb : e * b ^ 2 = d * a ^ 2 + h) (hf : e * f ^ 2 = d * c ^ 2 + h) :
    d * a ^ 2 = d * c ^ 2 := by
  have h₁ := ratio_le (b := b) (f := f) hD ha hc hc' (by omega) (by omega)
  have h₂ := ratio_le (b := f) (f := b) hD hc ha ha' (by omega) (by omega)
  rw [hb, hf] at h₁ h₂
  apply Nat.eq_of_mul_eq_mul_right hpos
  nlinarith

/-- At a common product kernel D, two small gaps have the same ratio
to the starting degree. This comparison needs no factorization of D. -/
private theorem cross_le {D N H n m h k u v : ℕ}
    (hD : H ^ 4 ≤ D) (hn : N ≤ n) (hm : m + k < 2 * N)
    (hh : h ≤ H) (hu : n * (n + h) = D * u ^ 2)
    (hv : m * (m + k) = D * v ^ 2) :
    (2 * n + h) * v ≤ (2 * m + k) * u := by
  have hsize : H ^ 2 * v < 2 * N := by
    have hs : (H ^ 2 * v) ^ 2 < (2 * N) ^ 2 := by
      calc
        _ = H ^ 4 * v ^ 2 := by ring
        _ ≤ D * v ^ 2 := Nat.mul_le_mul_right _ hD
        _ = m * (m + k) := hv.symm
        _ ≤ (m + k) ^ 2 := by nlinarith
        _ < _ := Nat.pow_lt_pow_left hm (by decide)
    exact lt_of_not_ge fun hge => hs.not_ge (Nat.pow_le_pow_left hge 2)
  by_contra! hgt
  have hpos : 0 < v := by
    by_contra! hzero
    simp [Nat.eq_zero_of_le_zero hzero] at hgt
  have hdiff : ((2 * m + k) * u) ^ 2 + (2 * n + h) * v ≤ ((2 * n + h) * v) ^ 2 := by
    have := Nat.mul_le_mul_left ((2 * n + h) * v) (Nat.succ_le_of_lt hgt)
    nlinarith [Nat.mul_le_mul_left ((2 * m + k) * u) hgt.le]
  have hid : ((2 * n + h) * v) ^ 2 + (k * u) ^ 2 =
      ((2 * m + k) * u) ^ 2 + (h * v) ^ 2 := by
    linear_combination 4 * v ^ 2 * hu - 4 * u ^ 2 * hv
  have hsmall : (h * v) ^ 2 < (2 * n + h) * v := by
    rw [mul_pow, sq v, ← mul_assoc]
    apply Nat.mul_lt_mul_of_pos_right _ hpos
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hh 2))
      (by omega : H ^ 2 * v < 2 * n + h)
  omega

public theorem product_kernel_ratio {D N H n m h k u v : ℕ}
    (hD : H ^ 4 ≤ D) (hn : N ≤ n) (hn' : n + h < 2 * N)
    (hm : N ≤ m) (hm' : m + k < 2 * N)
    (hh : h ≤ H) (hk : k ≤ H)
    (hu : n * (n + h) = D * u ^ 2) (hv : m * (m + k) = D * v ^ 2) :
    n * k = m * h := by
  have heq := Nat.le_antisymm (cross_le hD hn hm' hh hu hv) (cross_le hD hm hn' hk hv hu)
  have hs : (h * v) ^ 2 = (k * u) ^ 2 := by
    linear_combination ((2 * n + h) * v + (2 * m + k) * u) * heq -
      4 * v ^ 2 * hu + 4 * u ^ 2 * hv
  have hlin : h * v = k * u := by
    rcases lt_trichotomy (h * v) (k * u) with hlt | he | hgt
    · exact False.elim ((Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)).ne hs)
    · exact he
    · exact False.elim ((Nat.pow_lt_pow_left hgt (by decide : 2 ≠ 0)).ne hs.symm)
  have hvpos : 0 < v := by
    have hmpos : 0 < m := by omega
    have hp := Nat.mul_pos hmpos (show 0 < m + k by omega)
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hv
    omega
  apply Nat.eq_of_mul_eq_mul_right hvpos
  have he : n * v = m * u := by nlinarith
  nlinarith [congrArg (fun x => x * k) he, congrArg (fun x => m * x) hlin]

end Yamamura.Research.KernelBandSpacing
