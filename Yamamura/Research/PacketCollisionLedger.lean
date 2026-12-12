module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

public section

namespace Yamamura.Research.PacketCollisionLedger
open scoped BigOperators

/-- The remainder-tree leaf gives the gcd with the product of the other packets. -/
theorem cross_gcd_from_remainder (m a : ℕ) (hm : 0 < m) :
    m.gcd ((m * a % (m * m)) / m) = m.gcd a := by
  rw [Nat.mul_mod_mul_left, Nat.mul_div_cancel_left _ hm]
  exact (Nat.gcd_comm _ _).trans (Nat.gcd_rec m a).symm

/-- On a zero-valued packet, every other first-jet summand vanishes. -/
theorem jet_at_zero_packet {ι R : Type*} [DecidableEq ι] [CommRing R]
    (s : Finset ι) (w j : ι → R) {i : ι} (hi : i ∈ s) (hz : w i = 0) :
    (∑ k ∈ s, j k * ∏ l ∈ s.erase k, w l) =
      j i * ∏ l ∈ s.erase i, w l := by
  apply Finset.sum_eq_single i
  · intro k hk hki
    have hmem : i ∈ s.erase k := Finset.mem_erase.mpr ⟨Ne.symm hki, hi⟩
    rw [Finset.prod_eq_zero hmem hz, mul_zero]
  · exact fun h => False.elim (h hi)

/-- The packet-complement ratio does not require the regular multiplier again. -/
theorem common_factor_cancel {R : Type*} [CommRing R]
    (a b c : R) (h : c * c = 1) : (a * c) * (b * c) = a * b := by
  calc
    (a * c) * (b * c) = (a * b) * (c * c) := by ac_rfl
    _ = a * b := by rw [h, mul_one]

/-- A pair of distinct singleton parts contributes only the reciprocity sign. -/
theorem cross_singleton_pair (a b : ℕ) (ha : Odd a) (hb : Odd b)
    (hab : Nat.Coprime b a) :
    jacobiSym (a : ℤ) b * jacobiSym (b : ℤ) a =
      (-1 : ℤ) ^ (a / 2 * (b / 2)) := by
  have h : (b : ℤ).gcd a = 1 := by simpa [Int.gcd_eq_natAbs] using hab.gcd_eq_one
  rw [jacobiSym.quadratic_reciprocity ha hb, mul_assoc, ← pow_two, jacobiSym.sq_one h,
    mul_one]

end Yamamura.Research.PacketCollisionLedger
