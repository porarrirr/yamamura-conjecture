import Mathlib

namespace Yamamura.Research.RamifiedInflationLimit

/- Arithmetic of the cutoffs in the paper argument. This does not formalize
the p-adic harmonic congruence or the resultant bridge. -/

theorem pureCount_high (e a : ℕ) :
    min (2 * a) ((e + 2 * a - e) / 2) = a := by
  omega

theorem nonidentityCount_high (e a : ℕ) (ha : 1 ≤ a) :
    min (2 * a) ((e + 2 * a - e - 1) / 2) = a - 1 := by
  omega

theorem pureCount_low (e r w : ℕ) (h : w ≤ e + r) :
    min r ((w - e) / 2) = (w - e) / 2 := by
  omega

theorem nonidentityCount_low (e r w : ℕ) (h : w ≤ e + r) :
    min r ((w - e - 1) / 2) = (w - e - 1) / 2 := by
  omega

theorem high_nonidentity_same_parity (a b : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (h : a % 2 = b % 2) :
    (a - 1) % 2 = (b - 1) % 2 := by
  omega

end Yamamura.Research.RamifiedInflationLimit
