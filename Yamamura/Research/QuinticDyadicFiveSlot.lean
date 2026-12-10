import Mathlib

/-! Algebraic input for the quintic dyadic five-slot reciprocity identity.
Cyclic convolution rotation invariance and the exact `F16` cyclic-type factor
certificates are the stated first formal obligations. The dyadic lifting and
Hilbert reciprocity bridges remain mathematical obligations. -/

namespace Yamamura.Research.QuinticDyadicFiveSlot

open Polynomial

set_option maxRecDepth 10000

/-- Convolution on a finite cyclic group is rotation invariant: shifting one
factor by `s` shifts the other by `-s` without changing the sum. This is the
rotation invariance of the reciprocity vector `tau` under place-label rotation. -/
theorem cyclic_convolution_rotation {ι R : Type*} [AddCommGroup ι] [Fintype ι]
    [CommRing R] (f g : ι → R) (s : ι) :
    ∑ x, f (x - s) * g x = ∑ x, f x * g (x + s) := by
  exact Fintype.sum_bijective _ (Equiv.subRight s).bijective _ _
    (fun x => by simp [sub_add_cancel])

/-- Kernel-reduced binary modular exponentiation for exact order certificates. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow64 (x k m : Nat) : Nat := modPowAux x k m 64

/-- Exact dyadic order certificates at the first realization prime 151: the
base 2 has full order 15, its cube has exact order 5, and its fifth power exact
order 3. This is the `C3 × C5` three-type split behind the `F16` classification. -/
theorem quintic_order_certificates_151 :
    modPow64 2 15 151 = 1 ∧
    modPow64 2 5 151 = 32 ∧ modPow64 2 3 151 = 8 ∧
    modPow64 8 5 151 = 1 ∧ modPow64 8 1 151 = 8 ∧
    modPow64 32 3 151 = 1 ∧ modPow64 32 1 151 = 32 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact dyadic lifting constants for the actual Q3 degree and its residual. -/
theorem q3_dyadic_constants :
    641 ^ 2 = 410881 ∧ 410881 + 1 = 2 * 205441 ∧ (410881 - 1) / 2 = 205440 := by
  exact ⟨rfl, rfl, rfl⟩

end Yamamura.Research.QuinticDyadicFiveSlot
