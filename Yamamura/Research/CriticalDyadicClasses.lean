module

public import Yamamura.Research.DyadicDiscriminantMod8

/-! The actual Q3 polynomial evaluated modulo eight at a unit, and the
second digit that distinguishes the unit from its inverse. -/

@[expose] public section

namespace Yamamura.Research.CriticalDyadicClasses

open Polynomial DyadicDiscriminantMod8

variable {R : Type*} [CommRing R]

/-- The normalized Q3 value at x, with y the inverse of x in applications. -/
def digit (x y : R) : R :=
  1 + 2 * (y ^ 2 + 3 * x ^ 2) + 4 * (y ^ 3 + y + x)

private theorem normalize (x y : R) (h : x * y = 1) :
    4 * x + 2 * x ^ 2 + 4 * x ^ 3 + x ^ 4 + 4 * x ^ 5 + 6 * x ^ 6 =
    x ^ 4 * digit x y := by
  have h₁ : x ^ 4 * y ^ 3 = x := calc
    _ = x * (x * y) ^ 3 := by ring
    _ = x := by simp [h]
  have h₂ : x ^ 4 * y ^ 2 = x ^ 2 := calc
    _ = x ^ 2 * (x * y) ^ 2 := by ring
    _ = x ^ 2 := by simp [h]
  have h₃ : x ^ 4 * y = x ^ 3 := calc
    _ = x ^ 3 * (x * y) := by ring
    _ = x ^ 3 := by simp [h]
  unfold digit
  linear_combination -4 * h₁ - 2 * h₂ - 4 * h₃

/-- G is the integral polynomial L_n F_n. The odd scaling is shown explicitly. -/
theorem actual_digit (φ : ZMod 8 →+* R) {n : ℕ} (hn : 8 ≤ n)
    (hQ : n / 2 ^ (Nat.log 2 n - 2) = 6) (z y : R)
    (hy : z ^ (2 ^ (Nat.log 2 n - 2)) * y = 1) :
    let x := z ^ (2 ^ (Nat.log 2 n - 2))
    ((G n).map (Int.castRingHom (ZMod 8))).eval₂ φ z =
      φ ((L n / 2 ^ Nat.log 2 n : ℕ) : ZMod 8) * (x ^ 4 * digit x y) := by
  dsimp only
  rw [G_map_zmod8 hn, hQ, eval₂_mul, eval₂_C]
  congr 1
  simpa only [dyadicPolyMod8, eval₂_add, eval₂_mul, eval₂_pow, eval₂_C,
    eval₂_X, eval₂_ofNat, map_ofNat, pow_mul'] using normalize _ _ hy

/-- At an inverse pair the first digits coincide. The multiplicative unit
relating the two evaluations supplies the second digit. -/
theorem inverse_digit (x y : R) (h8 : (8 : R) = 0) :
    digit x y = digit y x * (1 + 4 * (x ^ 2 + y ^ 2 + x ^ 3 + y ^ 3)) := by
  unfold digit
  linear_combination
    -(y ^ 2 + x ^ 3 + (x ^ 2 + y ^ 2 + x ^ 3 + y ^ 3) *
      (x ^ 2 + 3 * y ^ 2 + 2 * (x ^ 3 + x + y))) * h8

/-- In the real subfield the pair product can give an unramified
quadratic class even when it becomes a local square in the CM field. -/
theorem pair_product (x y : R) (h8 : (8 : R) = 0) :
    digit x y * digit y x = 1 + 4 * (x ^ 4 + y ^ 4 + x ^ 3 + y ^ 3) := by
  unfold digit
  linear_combination
    (x ^ 2 + y ^ 2 + x + y + x ^ 4 + y ^ 4 + 5 * x ^ 2 * y ^ 2 +
      (y ^ 2 + 3 * x ^ 2) * (x ^ 3 + x + y) +
      (x ^ 2 + 3 * y ^ 2) * (y ^ 3 + y + x) +
      2 * (y ^ 3 + y + x) * (x ^ 3 + x + y)) * h8

private def twoDigits (a b : R) : R := 1 + 2 * a + 4 * b

private theorem twoDigits_mul (a b c d : R) (h8 : (8 : R) = 0) :
    twoDigits a b * twoDigits c d = twoDigits (a + c) (b + d + a * c) := by
  unfold twoDigits
  linear_combination (a * d + b * c + 2 * b * d) * h8

/-- The entire orbit at the exceptional prime 3, in the same modulo-eight ring. -/
theorem cubic_fibre (x y w : R) (h : x * y = 1)
    (hw : w ^ 2 + w + 1 = 0) (h8 : (8 : R) = 0) :
    digit x y * digit (x * w) (y * w ^ 2) *
      digit (x * w ^ 2) (y * w) = 1 + 4 * (1 + y ^ 3) := by
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have hw4 : w ^ 4 = w := by linear_combination w * hw3
  have hw6 : w ^ 6 = 1 := by linear_combination (w ^ 3 + 1) * hw3
  let u := y ^ 2
  let v := 3 * x ^ 2
  have hsum : (u + v) + (u * w + v * w ^ 2) + (u * w ^ 2 + v * w) = 0 := by
    linear_combination (u + v) * hw
  have hpairs :
      (u + v) * (u * w + v * w ^ 2) +
        ((u + v) + (u * w + v * w ^ 2)) * (u * w ^ 2 + v * w) = -3 * u * v := by
    linear_combination (u ^ 2 + v ^ 2 + 3 * u * v) * hw +
      (u ^ 2 + v ^ 2) * hw3 + u * v * hw4
  have huv : u * v = 3 := by
    dsimp [u, v]
    linear_combination 3 * (x * y + 1) * h
  have hleft : digit (x * w) (y * w ^ 2) =
      twoDigits (u * w + v * w ^ 2) (y ^ 3 + y * w ^ 2 + x * w) := by
    simp only [digit, twoDigits, u, v, mul_pow, ← pow_mul]
    norm_num1
    rw [hw4, hw6]
    ring
  have hright : digit (x * w ^ 2) (y * w) =
      twoDigits (u * w ^ 2 + v * w) (y ^ 3 + y * w + x * w ^ 2) := by
    simp only [digit, twoDigits, u, v, mul_pow, ← pow_mul]
    norm_num1
    rw [hw3, hw4]
    ring
  change twoDigits (u + v) (y ^ 3 + y + x) * _ * _ = _
  rw [hleft, hright, twoDigits_mul _ _ _ _ h8, twoDigits_mul _ _ _ _ h8, hsum]
  unfold twoDigits
  linear_combination 4 * (x + y) * hw + 4 * hpairs - 12 * huv + (y ^ 3 - 5) * h8

end Yamamura.Research.CriticalDyadicClasses
