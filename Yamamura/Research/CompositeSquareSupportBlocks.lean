import Mathlib

/-! Elementary algebra for exact-support character blocks. Candidate, not
kernel-checked in this environment. The actual norm bridge is not formalized. -/
namespace Yamamura.Research.CompositeSquareSupportBlocks

variable {G : Type*} [CommGroup G]

def blockDiff (x : G) (f : G → ZMod 2) : G → ZMod 2 :=
  fun t => f (t * x) + f t

private theorem twice_zero (a : ZMod 2) : a + a = 0 := by
  calc
    a + a = (2 : ZMod 2) * a := by ring
    _ = 0 := by rw [show (2 : ZMod 2) = 0 by decide, zero_mul]

def telescoping (x : G) (f : G → ZMod 2) (t : G) : ℕ → ZMod 2
  | 0 => 0
  | m + 1 => telescoping x f t m + blockDiff x f (t * x ^ m)

theorem telescope_eq (x : G) (f : G → ZMod 2) (t : G) (m : ℕ) :
    telescoping x f t m = blockDiff (x ^ m) f t := by
  induction m with
  | zero => simp [telescoping, blockDiff, twice_zero]
  | succ m ih =>
    simp only [telescoping, ih, blockDiff]
    calc
      (f (t * x ^ m) + f t) + (f (t * x ^ m * x) + f (t * x ^ m)) =
          (f (t * x ^ m) + f (t * x ^ m)) + (f (t * x ^ m * x) + f t) := by
            ac_rfl
      _ = f (t * x ^ (m + 1)) + f t := by
        rw [twice_zero, zero_add, pow_succ, mul_assoc]

theorem blockDiff_identity (f : G → ZMod 2) : blockDiff 1 f = 0 := by
  funext t
  simp [blockDiff, twice_zero]

theorem blockDiff_antipodal (a : G) (f : G → ZMod 2)
    (h : ∀ t, f (t * a) = f t + 1) :
    blockDiff a f = fun _ => 1 := by
  funext t
  change f (t * a) + f t = 1
  rw [h]
  calc
    f t + 1 + f t = (f t + f t) + 1 := by ac_rfl
    _ = 1 := by rw [twice_zero, zero_add]

theorem blockDiff_antipodal_mixed (x a : G) (f : G → ZMod 2)
    (h : ∀ t, f (t * a) = f t + 1) :
    blockDiff x (blockDiff a f) = 0 := by
  rw [blockDiff_antipodal a f h]
  funext t
  change (1 : ZMod 2) + 1 = 0
  exact twice_zero 1

end Yamamura.Research.CompositeSquareSupportBlocks
