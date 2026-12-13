module

public import Yamamura.Research.PacketCollisionLedger

public section

namespace Yamamura.Research.PacketSupportCertificate

open scoped BigOperators
open PacketCollisionLedger

/-- A set has at most one geometric contact. -/
def AtMostOneContact {ι R : Type*} [Zero R] (s : Finset ι) (w : ι → R) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, w i = 0 → w j = 0 → i = j

/-- At a prime with a new contact, a carrier prime to the specified prime forces uniqueness in
the new packet and excludes any earlier contact. The reduction hypotheses
can use unit multiples of the three integer quantities. -/
theorem certified_contact_at_prime {ι R : Type*} [DecidableEq ι] [CommRing R] [IsDomain R]
    (p M J P : ℕ) [CharP R p] (hp : p.Prime)
    (old s : Finset ι) (w j : ι → R)
    (hM : (M : R) = 0 ↔ ∏ i ∈ s, w i = 0)
    (hJ : (J : R) = 0 ↔ (∑ k ∈ s, j k * ∏ l ∈ s.erase k, w l) = 0)
    (hP : (P : R) = 0 ↔ ∏ i ∈ old, w i = 0)
    (hweight : ∀ i ∈ s, j i ≠ 0)
    (hcert : ¬ p ∣ M.gcd ((J % M * (P % M)) % M))
    (hcontact : ∃ i ∈ s, w i = 0) :
    (∃ i ∈ s, w i = 0 ∧ ∀ t ∈ s, w t = 0 → t = i) ∧
      (∏ i ∈ old, w i) ≠ 0 := by
  obtain ⟨i, hi, hz⟩ := hcontact
  have hzero : (∏ t ∈ s, w t) = 0 := Finset.prod_eq_zero hi hz
  have hdvdM : p ∣ M := (CharP.cast_eq_zero_iff R p M).mp (hM.mpr hzero)
  have hno : ¬ (p ∣ J ∨ p ∣ P) := by
    intro hd
    have hc := (prime_dvd_union_gcd M J P p hp).mpr ⟨hdvdM, hd⟩
    exact hcert hc
  constructor
  · apply (jet_ne_zero_iff_unique_contact s w j hzero hweight).mp
    intro hj
    exact hno (Or.inl ((CharP.cast_eq_zero_iff R p J).mp (hJ.mpr hj)))
  · intro hp0
    exact hno (Or.inr ((CharP.cast_eq_zero_iff R p P).mp (hP.mpr hp0)))

/-- An exact incremental cut preserves the old at-most-one-contact property. -/
theorem certified_union_step_at_prime {ι R : Type*} [DecidableEq ι] [CommRing R] [IsDomain R]
    (p M J P : ℕ) [CharP R p] (hp : p.Prime)
    (old s : Finset ι) (w j : ι → R)
    (hM : (M : R) = 0 ↔ ∏ i ∈ s, w i = 0)
    (hJ : (J : R) = 0 ↔ (∑ k ∈ s, j k * ∏ l ∈ s.erase k, w l) = 0)
    (hP : (P : R) = 0 ↔ ∏ i ∈ old, w i = 0)
    (hweight : ∀ i ∈ s, j i ≠ 0)
    (hcert : ¬ p ∣ M.gcd ((J % M * (P % M)) % M))
    (hold : AtMostOneContact old w) :
    AtMostOneContact (old ∪ s) w := by
  intro i hi t ht hi0 ht0
  by_cases hs : ∃ a ∈ s, w a = 0
  · obtain ⟨⟨a, ha, ha0, hu⟩, hpast⟩ :=
      certified_contact_at_prime p M J P hp old s w j hM hJ hP hweight hcert hs
    have his : i ∈ s :=
      (Finset.mem_union.mp hi).resolve_left (fun h => hpast (Finset.prod_eq_zero h hi0))
    have hts : t ∈ s :=
      (Finset.mem_union.mp ht).resolve_left (fun h => hpast (Finset.prod_eq_zero h ht0))
    exact (hu i his hi0).trans (hu t hts ht0).symm
  · have hio : i ∈ old := (Finset.mem_union.mp hi).resolve_right (fun h => hs ⟨i, h, hi0⟩)
    have hto : t ∈ old := (Finset.mem_union.mp ht).resolve_right (fun h => hs ⟨t, h, ht0⟩)
    exact hold i hio t hto hi0 ht0

/-- At a prime with a new contact, a unit union carrier forces uniqueness in
the new packet and excludes any earlier contact. The reduction hypotheses
can use unit multiples of the three integer quantities. -/
theorem certified_contact {ι R : Type*} [DecidableEq ι] [CommRing R] [IsDomain R]
    (p M J P : ℕ) [CharP R p] (hp : p.Prime)
    (old s : Finset ι) (w j : ι → R)
    (hM : (M : R) = 0 ↔ ∏ i ∈ s, w i = 0)
    (hJ : (J : R) = 0 ↔ (∑ k ∈ s, j k * ∏ l ∈ s.erase k, w l) = 0)
    (hP : (P : R) = 0 ↔ ∏ i ∈ old, w i = 0)
    (hweight : ∀ i ∈ s, j i ≠ 0)
    (hcert : M.gcd ((J % M * (P % M)) % M) = 1)
    (hcontact : ∃ i ∈ s, w i = 0) :
    (∃ i ∈ s, w i = 0 ∧ ∀ t ∈ s, w t = 0 → t = i) ∧
      (∏ i ∈ old, w i) ≠ 0 := by
  apply certified_contact_at_prime p M J P hp old s w j hM hJ hP hweight _ hcontact
  rw [hcert]
  intro hdiv
  exact (not_le_of_gt hp.one_lt) (Nat.le_of_dvd (by decide) hdiv)

/-- An exact incremental cut preserves the old at-most-one-contact property. -/
theorem certified_union_step {ι R : Type*} [DecidableEq ι] [CommRing R] [IsDomain R]
    (p M J P : ℕ) [CharP R p] (hp : p.Prime)
    (old s : Finset ι) (w j : ι → R)
    (hM : (M : R) = 0 ↔ ∏ i ∈ s, w i = 0)
    (hJ : (J : R) = 0 ↔ (∑ k ∈ s, j k * ∏ l ∈ s.erase k, w l) = 0)
    (hP : (P : R) = 0 ↔ ∏ i ∈ old, w i = 0)
    (hweight : ∀ i ∈ s, j i ≠ 0)
    (hcert : M.gcd ((J % M * (P % M)) % M) = 1)
    (hold : AtMostOneContact old w) :
    AtMostOneContact (old ∪ s) w := by
  apply certified_union_step_at_prime p M J P hp old s w j hM hJ hP hweight _ hold
  rw [hcert]
  intro hdiv
  exact (not_le_of_gt hp.one_lt) (Nat.le_of_dvd (by decide) hdiv)

/-- The next product zero-test is invariant under the same disjoint union. -/
theorem product_zero_state {ι R : Type*} [DecidableEq ι] [CommRing R] [IsDomain R]
    (old s : Finset ι) (w : ι → R) (P M : ℕ) (hdis : Disjoint old s)
    (hP : (P : R) = 0 ↔ ∏ i ∈ old, w i = 0)
    (hM : (M : R) = 0 ↔ ∏ i ∈ s, w i = 0) :
    ((P * M : ℕ) : R) = 0 ↔ ∏ i ∈ old ∪ s, w i = 0 := by
  rw [Nat.cast_mul, Finset.prod_union hdis, mul_eq_zero, mul_eq_zero, hP, hM]

end Yamamura.Research.PacketSupportCertificate
