import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Yamamura.Research.FiftyNineBandTwenty

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Finite inverse certificates, checked below by multiplication. -/
def inversesP : List ℕ := [0, 1, 30, 20, 15, 12, 10, 17, 37, 46, 6, 43, 5, 50, 38, 4, 48, 7, 23, 28, 3, 45, 51, 18, 32, 26, 25, 35, 19, 57, 2, 40, 24, 34, 33, 27, 41, 8, 14, 56, 31, 36, 52, 11, 55, 21, 9, 54, 16, 53, 13, 22, 42, 49, 47, 44, 39, 29, 58]

def inversesP2Prefix : List ℕ := [0, 1, 1741, 2321, 2611, 2785, 2901, 1492, 3046, 1934, 3133, 633, 3191, 2410, 746, 3249, 1523, 2662, 967, 2565, 3307]

theorem inverses_p_valid :
    (List.range 58).all (fun i => ((i+1)*inversesP[i+1]!)%59 == 1) = true := by decide

theorem inverses_p2_valid :
    (List.range 20).all (fun i => ((i+1)*inversesP2Prefix[i+1]!)%3481 == 1) = true := by decide

def coeff (j : ℕ) : ℕ :=
  if j%59=0 then inversesP2Prefix[j/59]! else 59*inversesP[j%59]!

def firstBlock : ℕ :=
  ((List.range 1180).reverse).foldl (fun x j => ((x+coeff (j+1))*53)%3481) 0

theorem first_block_digit : firstBlock = 1298 := by decide

/-- Accumulated normalized digit and next power of 53, modulo 59. -/
def step : ℕ → ℕ × ℕ
  | 0 => (firstBlock/59,53^21%59)
  | a+1 =>
    let (v,z) := step a
    ((v+z*inversesP[a+1]!)%59,(z*53)%59)

theorem linear_digit_always_nonzero :
    (List.range 59).all (fun a => (step a).1 != 0) = true := by decide

/-- Surviving exponents are unable to distinguish any wild root. -/
theorem wild_power_invariant {M : Type*} [CommMonoid M]
    (t w : M) {d b : ℕ} (hd : w^d=1) (hb : d ∣ b) :
    (t*w)^b = t^b := by
  obtain ⟨j,rfl⟩ := hb
  rw [mul_pow, pow_mul w, hd, one_pow, mul_one]

theorem tame_lift_and_odd_order :
    (53 : ZMod 3481)^29 = 1 ∧
    (53 : ZMod 59) ≠ 1 ∧ Nat.Prime 29 ∧
    (42 : ZMod 59)^29 = -1 := by decide

end Yamamura.Research.FiftyNineBandTwenty
