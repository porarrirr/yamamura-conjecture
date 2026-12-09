module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

public section

namespace Yamamura.FullDyadicFourier

/-- Mod-8 Laurent autocorrelation for the six Q3 harmonic coefficients. -/
def q3Auto (j : ℕ) : ℕ :=
  let a : List ℕ := [4,2,4,1,4,6]
  ((a.zip (a.drop j)).map (fun ab => ab.1 * ab.2)).sum % 8

theorem q3Autocorrelation :
    (List.range 6).map q3Auto = [1,0,0,4,4,0] := by decide

/-- The two three-layer terms with the same character value cancel
in characteristic two, leaving the inverse-character factor. -/
theorem addThreeLayers {R : Type*} [CommRing R] [CharP R 2] (a b : R) :
    (1 + a) + (b + a) = 1 + b := by
  have h : a + a = 0 := by
    rw [← two_mul]
    have hz : (2 : R) = 0 := CharP.cast_eq_zero R 2
    rw [hz, zero_mul]
  calc
    (1 + a) + (b + a) = (1 + b) + (a+a) := by ring
    _ = 1 + b := by rw [h, add_zero]

theorem p883_prime : Nat.Prime 883 := by norm_num

theorem p883_stationary_order_data :
    Nat.powMod 881 441 883 = 1 ∧ Nat.powMod 881 147 883 = 337 ∧
    Nat.powMod 881 63 883 = 626 ∧ Nat.powMod 779687 883 779689 = 244589 ∧
    Nat.powMod 244589 441 779689 = 1 := by decide

theorem p883_quartic_factor (x : ZMod 883) :
    x^4 - 12*x^2 - 64*x + 324 =
      (x^2 + 208*x - 313) * (x^2 - 208*x + 298) := by
  ring_nf
  have h1 : (-93274 : ZMod 883) = 324 := by decide
  have h2 : (127088 : ZMod 883) = -64 := by decide
  have h3 : (43279 : ZMod 883) = 12 := by decide
  rw [h1, h2, h3]
  ring

theorem p883_quartic_characters :
    (208*208 + 4*313 : ℕ) % 883 = 366 ∧
    (208*208 - 4*298 : ℕ) % 883 = 571 ∧
    Nat.powMod 366 441 883 = 882 ∧ Nat.powMod 571 441 883 = 882 := by decide

def seedDegree : ℕ := 9 * 49^92

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 10000 in
/-- Strict inequalities in both logarithmic windows at the seed. -/
theorem seedWindows :
    (6 * 2^519 < 4 * seedDegree ∧ 4 * seedDegree < 7 * 2^519) ∧
    (2 * 883^53 < seedDegree ∧ seedDegree < 3 * 883^53) ∧
    seedDegree / 883^52 = 2*883+63 := by decide

/-- A term in the independently computed sparse stationary evaluation.
The inverse is evaluated by Euler exponentiation modulo 883². -/
def band883Term (k : ℕ) : ℕ :=
  let z := Nat.powMod 244589 k 779689
  if k % 883 = 0 then
    z * Nat.powMod (k / 883) 778805 779689 % 779689
  else
    883 * z * Nat.powMod k 778805 779689 % 779689

def band883Value : ℕ :=
  (List.range (2 * 883 + 63)).foldl
    (fun a k => (a + band883Term (k + 1)) % 779689) 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- The normalized harmonic value at the stationary lift has depth one. -/
theorem p883_direct_stationary_value :
    band883Value = 414127 ∧ 414127 = 883*469 := by decide

/-- The exact polynomial identity used before dividing by 64 to
take the norm of the oriented probe. -/
theorem orientedNormIdentity {R : Type*} [CommRing R] (x : R) :
    (43+41*x+8*x^2)^2 + 7*(9+9*x+2*x^2)^2 -
      64*(435+411*x+80*x^2) = (908+92*x)*(x^3-21*x-28) := by ring

def hilbertOddBit (u v w : ℕ) : ℕ :=
  ((u*u-1)/8*v + ((u-1)/2)*((w-1)/2)) % 2

theorem orientedProbeDyadicBits :
    (hilbertOddBit 7 1 3 + hilbertOddBit 5 0 7 + hilbertOddBit 7 2 5) % 2 = 1 ∧
    (hilbertOddBit 7 0 7 + hilbertOddBit 5 2 5 + hilbertOddBit 7 1 3) % 2 = 0 ∧
    (hilbertOddBit 7 2 5 + hilbertOddBit 5 1 3 + hilbertOddBit 7 0 7) % 2 = 0 :=
  by decide

end Yamamura.FullDyadicFourier
