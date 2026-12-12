module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.CyclicDifferenceInput

/-- The antipodal root-of-unity input: an element of exact order `2^(h+1)` in a
field has its half-power equal to `-1`, the algebraic core of the antipodal
finite-difference identity `f(j + B/2) = f(j) + 1`. -/
public theorem pow_half_order_eq_neg_one {F : Type*} [Field F] {x : F} {h : ℕ}
    (hx : orderOf x = 2 ^ (h + 1)) :
    x ^ (2 ^ h) = -1 := by
  have hexp : 2 ^ h * 2 = 2 ^ (h + 1) := by
    rw [← pow_succ]
  have hy2 : (x ^ (2 ^ h)) ^ 2 = 1 := by
    rw [← pow_mul, hexp, ← hx]
    exact pow_orderOf_eq_one x
  have hyne : x ^ (2 ^ h) ≠ 1 := by
    intro hy
    have hdvd : orderOf x ∣ 2 ^ h := orderOf_dvd_of_pow_eq_one hy
    rw [hx] at hdvd
    have hle : 2 ^ (h + 1) ≤ 2 ^ h := Nat.le_of_dvd (pow_pos (by decide) _) hdvd
    have hm : 0 < 2 ^ h := pow_pos (by decide) h
    have hlt : 2 ^ h < 2 ^ (h + 1) := by
      rw [pow_succ]
      omega
    omega
  rcases (sq_eq_one_iff.mp hy2) with h1 | hneg
  · exact absurd h1 hyne
  · exact hneg

/-- In characteristic two the finite-difference operator is nilpotent on
`2^h`-periodic data: the Frobenius collapse `(x + 1)^(2^h) = x^(2^h) + 1`. -/
public theorem add_one_pow_two_pow_char_two {R : Type*} [CommRing R] [CharP R 2]
    (x : R) (h : ℕ) :
    (x + 1) ^ (2 ^ h) = x ^ (2 ^ h) + 1 := by
  rw [add_pow_char_pow (R := R) (p := 2) x 1 h]
  simp

/-- The nilpotence corollary: on `2^h`-periodic multiplicative data the shifted
difference vanishes exactly, `(x·1)^(2^h)` collapses the cyclic shift. -/
public theorem pow_two_pow_period_collapse {R : Type*} [CommRing R] [CharP R 2]
    (x : R) (h : ℕ) :
    (x - 1) ^ (2 ^ h) = x ^ (2 ^ h) - 1 := by
  rw [sub_pow_char_pow (R := R) (p := 2) x 1 h]
  simp

end Yamamura.Research.CyclicDifferenceInput
