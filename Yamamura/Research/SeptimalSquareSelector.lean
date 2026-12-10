import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-! Characteristic-seven algebra for the six leading harmonic bands.
The passage to the actual discriminant is in the strategy note. -/
namespace Yamamura.Research.SeptimalSquareSelector
variable {R : Type*} [CommRing R]

theorem band2 (x : R) (h7 : (7 : R) = 0) :
    (4)*x^2 + x = 4*x*(x + 2) := by
  linear_combination ((-1)*x) * h7

theorem band3 (x : R) (h7 : (7 : R) = 0) :
    (5)*x^3 + (4)*x^2 + x = 5*x*(x^2 + (-2)*x + 3) := by
  linear_combination ((2)*x^2 + (-2)*x) * h7

theorem band4 (x : R) (h7 : (7 : R) = 0) :
    (2)*x^4 + (5)*x^3 + (4)*x^2 + x = 2*x*(x^3 + (-1)*x^2 + (-5)*x + -3) := by
  linear_combination (x^3 + (2)*x^2 + x) * h7

theorem band5 (x : R) (h7 : (7 : R) = 0) :
    (3)*x^5 + (2)*x^4 + (5)*x^3 + (4)*x^2 + x = 3*x*(x^4 + (3)*x^3 + (-3)*x^2 + (-1)*x + -2) := by
  linear_combination ((-1)*x^4 + (2)*x^3 + x^2 + x) * h7

theorem band6 (x : R) (h7 : (7 : R) = 0) :
    (6)*x^6 + (3)*x^5 + (2)*x^4 + (5)*x^3 + (4)*x^2 + x = 6*x*(x^5 + (-3)*x^4 + (-9)*x^3 + (23)*x^2 + (24)*x + -36) := by
  linear_combination ((3)*x^5 + (8)*x^4 + (-19)*x^3 + (-20)*x^2 + (31)*x) * h7

theorem band3_half_order (x : R) (h7 : (7 : R) = 0)
    (hf : x^2 + (-2)*x + 3 = 0) : x^24 = -1 := by
  have h2 : x^2 = (2)*x + -3 := by
    calc
      x^2 = x^1 * x^1 := pow_add x 1 1
      _ = (2)*x + -3 := by
        rw [pow_one]
        linear_combination (1) * hf + (0) * h7
  have h4 : x^4 = (3)*x + -3 := by
    calc
      x^4 = x^2 * x^2 := pow_add x 2 2
      _ = (3)*x + -3 := by
        rw [h2]
        linear_combination (4) * hf + ((-1)*x) * h7
  have h8 : x^8 = 3 := by
    calc
      x^8 = x^4 * x^4 := pow_add x 4 4
      _ = 3 := by
        rw [h4]
        linear_combination (9) * hf + (-3) * h7
  have h16 : x^16 = 2 := by
    calc
      x^16 = x^8 * x^8 := pow_add x 8 8
      _ = 2 := by
        rw [h8]
        linear_combination (0) * hf + (1) * h7
  calc
    x^24 = x^16 * x^8 := pow_add x 16 8
    _ = -1 := by
      rw [h16, h8]
      linear_combination (0) * hf + (1) * h7

theorem band5_half_order (x : R) (h7 : (7 : R) = 0)
    (hf : x^4 + (3)*x^3 + (-3)*x^2 + (-1)*x + -2 = 0) : x^1200 = -1 := by
  have h2 : x^2 = x^2 := by
    rfl
  have h4 : x^4 = (-3)*x^3 + (3)*x^2 + x + 2 := by
    calc
      x^4 = x^2 * x^2 := pow_add x 2 2
      _ = (-3)*x^3 + (3)*x^2 + x + 2 := by
        rw [h2]
        linear_combination (1) * hf + (0) * h7
  have h8 : x^8 = (3)*x^3 + (-2)*x^2 + (2)*x + -2 := by
    calc
      x^8 = x^4 * x^4 := pow_add x 4 4
      _ = (3)*x^3 + (-2)*x^2 + (2)*x + -2 := by
        rw [h4]
        linear_combination ((9)*x^2 + (-45)*x + 165) * hf + ((-90)*x^3 + (69)*x^2 + (11)*x + 48) * h7
  have h16 : x^16 = x^3 + (2)*x^2 + (-3)*x + 2 := by
    calc
      x^16 = x^8 * x^8 := pow_add x 8 8
      _ = x^3 + (2)*x^2 + (-3)*x + 2 := by
        rw [h8]
        linear_combination ((9)*x^2 + (-39)*x + 160) * hf + ((-87)*x^3 + (67)*x^2 + (11)*x + 46) * h7
  have h32 : x^32 = (2)*x^3 + (2)*x := by
    calc
      x^32 = x^16 * x^16 := pow_add x 16 16
      _ = (2)*x^3 + (2)*x := by
        rw [h16]
        linear_combination (x^2 + x + -2) * hf + ((2)*x^2 + (-2)*x) * h7
  have h64 : x^64 = (3)*x^3 + (-3)*x := by
    calc
      x^64 = x^32 * x^32 := pow_add x 32 32
      _ = (3)*x^3 + (-3)*x := by
        rw [h32]
        linear_combination ((4)*x^2 + (-12)*x + 56) * hf + ((-29)*x^3 + (24)*x^2 + (5)*x + 16) * h7
  have h128 : x^128 = x^3 + (-3)*x^2 + x + -2 := by
    calc
      x^128 = x^64 * x^64 := pow_add x 64 64
      _ = x^3 + (-3)*x^2 + x + -2 := by
        rw [h64]
        linear_combination ((9)*x^2 + (-27)*x + 90) * hf + ((-49)*x^3 + (39)*x^2 + (5)*x + 26) * h7
  have h256 : x^256 = (2)*x^3 + (3)*x^2 + (-2)*x + 2 := by
    calc
      x^256 = x^128 * x^128 := pow_add x 128 128
      _ = (2)*x^3 + (3)*x^2 + (-2)*x + 2 := by
        rw [h128]
        linear_combination (x^2 + (-9)*x + 41) * hf + ((-23)*x^3 + (18)*x^2 + (3)*x + 12) * h7
  have h512 : x^512 = (3)*x^3 + (-2)*x + 2 := by
    calc
      x^512 = x^256 * x^256 := pow_add x 256 256
      _ = (3)*x^3 + (-2)*x + 2 := by
        rw [h256]
        linear_combination ((4)*x^2 + 13) * hf + ((-6)*x^3 + (9)*x^2 + x + 4) * h7
  have h1024 : x^1024 = (2)*x^3 + (3)*x^2 + (-1)*x := by
    calc
      x^1024 = x^512 * x^512 := pow_add x 512 512
      _ = (2)*x^3 + (3)*x^2 + (-1)*x := by
        rw [h512]
        linear_combination ((9)*x^2 + (-27)*x + 96) * hf + ((-50)*x^3 + (40)*x^2 + (5)*x + 28) * h7
  have h1152 : x^1152 = (2)*x + 1 := by
    calc
      x^1152 = x^1024 * x^128 := pow_add x 1024 128
      _ = (2)*x + 1 := by
        rw [h1024, h128]
        linear_combination ((2)*x^2 + (-9)*x + 25) * hf + ((-14)*x^3 + (9)*x^2 + x + 7) * h7
  have h1184 : x^1184 = (-3)*x^3 + (2)*x^2 + (-1)*x + 1 := by
    calc
      x^1184 = x^1152 * x^32 := pow_add x 1152 32
      _ = (-3)*x^3 + (2)*x^2 + (-1)*x + 1 := by
        rw [h1152, h32]
        linear_combination (4) * hf + ((-1)*x^3 + (2)*x^2 + x + 1) * h7
  calc
    x^1200 = x^1184 * x^16 := pow_add x 1184 16
    _ = -1 := by
      rw [h1184, h16]
      linear_combination ((-3)*x^2 + (5)*x + -12) * hf + ((5)*x^3 + (-4)*x^2 + (-1)*x + -3) * h7

def bandFiveNegative : List Nat :=
  [25,129,169,289,409,481,489,625,729,769,825,841,1009,1081,1161,
   1201,1209,1225,1249,1441,1521,1561,1609,1641,1681,1689,1801,1825,
   1849,1969,2001,2025,2041,2049,2089,2121,2161,2361]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem bandFiveDensityNumerator :
    ((List.range 600).filter (fun k => ((2*k+1)^2 % 2400) ∈ bandFiveNegative)).length = 308 := by
  decide

end Yamamura.Research.SeptimalSquareSelector
