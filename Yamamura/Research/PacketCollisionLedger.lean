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

/-- Reduction modulo the new packet does not change the union carrier. -/
theorem gcd_product_residue (m j p : ℕ) :
    m.gcd ((j % m * (p % m)) % m) = m.gcd (j * p) := by
  rw [← Nat.mul_mod]
  exact (Nat.gcd_comm _ _).trans (Nat.gcd_rec m (j * p)).symm

/-- One gcd against the product residue certifies both packet cuts. -/
theorem union_gcd_criterion (m j p : ℕ) :
    m.gcd ((j % m * (p % m)) % m) = 1 ↔ m.gcd j = 1 ∧ m.gcd p = 1 := by
  rw [gcd_product_residue]
  exact Nat.coprime_mul_iff_right

/-- The carrier contains exactly the primes dividing either of the two cuts. -/
theorem prime_dvd_union_gcd (m j p q : ℕ) (hq : q.Prime) :
    q ∣ m.gcd ((j % m * (p % m)) % m) ↔ q ∣ m ∧ (q ∣ j ∨ q ∣ p) := by
  rw [gcd_product_residue, Nat.dvd_gcd_iff, hq.dvd_mul]

/-- The finite product first jet is the weighted omission sum, without divisions. -/
theorem product_first_jet {ι R : Type*} [DecidableEq ι] [CommRing R]
    (s : Finset ι) (w j : ι → R) (t : R) (ht : t * t = 0) :
    (∏ a ∈ s, (w a + t * j a)) =
      (∏ a ∈ s, w a) + t * (∑ a ∈ s, j a * ∏ b ∈ s.erase a, w b) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, Finset.prod_insert ha, Finset.sum_insert ha, Finset.erase_insert ha]
      have hsum :
          (∑ k ∈ s, j k * ∏ l ∈ (insert a s).erase k, w l) =
            w a * (∑ k ∈ s, j k * ∏ l ∈ s.erase k, w l) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        have hka : k ≠ a := fun h => ha (h ▸ hk)
        rw [Finset.erase_insert_of_ne hka.symm, Finset.prod_insert (fun h => ha (Finset.mem_erase.mp h).2)]
        ac_rfl
      rw [hsum]
      calc
        _ = w a * (∏ k ∈ s, w k) +
              t * (j a * (∏ k ∈ s, w k) + w a * (∑ k ∈ s, j k * ∏ l ∈ s.erase k, w l)) +
              (t * t) * (j a * (∑ k ∈ s, j k * ∏ l ∈ s.erase k, w l)) := by ring
        _ = _ := by rw [ht, zero_mul, add_zero]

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

/-- A weighted first jet detects the unique contact whenever the packet norm is zero. -/
theorem jet_ne_zero_iff_unique_contact {ι R : Type*} [DecidableEq ι] [CommRing R]
    [IsDomain R] (s : Finset ι) (w j : ι → R)
    (hzero : (∏ i ∈ s, w i) = 0) (hj : ∀ i ∈ s, j i ≠ 0) :
    (∑ k ∈ s, j k * ∏ l ∈ s.erase k, w l) ≠ 0 ↔
      ∃ i ∈ s, w i = 0 ∧ ∀ t ∈ s, w t = 0 → t = i := by
  obtain ⟨i, hi, hz⟩ := Finset.prod_eq_zero_iff.mp hzero
  rw [jet_at_zero_packet s w j hi hz]
  constructor
  · intro hn
    refine ⟨i, hi, hz, ?_⟩
    intro t ht ht0
    by_contra hti
    exact hn (by rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hti, ht⟩) ht0, mul_zero])
  · rintro ⟨t, ht, ht0, htunique⟩
    have hti : i = t := htunique i hi hz
    subst t
    apply mul_ne_zero (hj i hi)
    intro h
    obtain ⟨r, hr, hr0⟩ := Finset.prod_eq_zero_iff.mp h
    have hr' := Finset.mem_erase.mp hr
    exact hr'.1 (htunique r hr'.2 hr0)

/-- A positive index below twice a positive band width has at most one such multiple. -/
theorem unique_positive_band_multiple {h n i : ℕ} (hi : 0 < i) (hin : i ≤ n)
    (hn : n < 2 * h) (hdiv : h ∣ i) : i = h := by
  obtain ⟨k, rfl⟩ := hdiv
  have hk2 : k < 2 := Nat.lt_of_mul_lt_mul_left
    (lt_of_le_of_lt hin (by simpa only [Nat.mul_comm] using hn))
  have hk0 : k ≠ 0 := by
    intro h
    simp [h] at hi
  have hk : k = 1 := by omega
  simp [hk]

/-- A monomial weight has no zeros among positive-order roots of unity. -/
theorem monomial_weight_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {z : R} {n : ℕ} (hn : n ≠ 0) (hz : z ^ n = 1) (k : ℕ) : z ^ k ≠ 0 := by
  apply pow_ne_zero
  intro h
  rw [h, zero_pow hn] at hz
  exact zero_ne_one hz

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
