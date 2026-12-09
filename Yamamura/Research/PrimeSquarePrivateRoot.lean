module

public import Mathlib

@[expose] public section

namespace Yamamura.Research

/-- Elementary bound once the two odd root residue classes have been established.
The prime-square root dichotomy and its actual norm application are not formalized here. -/
theorem primeSquarePrivateRootLower
    (m r t : ℕ) (_hr : 0 < r) (hrm : r ≤ m)
    (hres : t % (2 * m) = r ∨ t % (2 * m) = 2 * m - r) :
    r ≤ t := by
  have hle := Nat.mod_le t (2 * m)
  rcases hres with h | h <;> omega

/-- If the root is above the modulus, its first admissible value is the
larger of the two representatives. -/
theorem primeSquarePrivateRootLarge
    (m r t : ℕ) (hr : 0 < r) (hrm : r ≤ m) (ht : m < t)
    (hres : t % (2 * m) = r ∨ t % (2 * m) = 2 * m - r) :
    2 * m - r ≤ t := by
  by_contra h
  have hlt : t < 2 * m := by omega
  have heq : t % (2 * m) = t := Nat.mod_eq_of_lt hlt
  rw [heq] at hres
  rcases hres with h | h <;> omega

end Yamamura.Research
