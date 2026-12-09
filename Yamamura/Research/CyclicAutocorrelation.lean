module

public import Mathlib

@[expose] public section

/-! Kernel-checked cyclic autocorrelation symmetry used by the reciprocal
trace certificate.  The trace determinant identity itself is not formalized. -/

namespace Yamamura.Research.CyclicAutocorrelation

def cyclicAutoCorr (n : ℕ) [NeZero n] {R : Type*} [CommRing R]
    (a : ZMod n → R) (k : ZMod n) : R :=
  ∑ x : ZMod n, a x * a (x + k)

theorem cyclicAutoCorr_neg (n : ℕ) [NeZero n] {R : Type*} [CommRing R]
    (a : ZMod n → R) (k : ZMod n) :
    cyclicAutoCorr n a k = cyclicAutoCorr n a (-k) := by
  unfold cyclicAutoCorr
  have h := Equiv.sum_comp (Equiv.addLeft k) (fun x : ZMod n => a x * a (x - k))
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc, mul_comm] using h

end Yamamura.Research.CyclicAutocorrelation
