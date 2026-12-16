module

public import Yamamura.Research.TruncatedLogConductorProduct
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.Ring

/-! A private prime of the integral resultant detects products of actual
discriminants across different odd-square degrees, even after a fixed twist. -/

@[expose] public section
namespace Yamamura.Research.PrivateDegreeRank

open TruncatedLogConductorProduct ClearedTruncatedLog

private noncomputable def scale (n : ℕ) : ℚ :=
  (denominator n : ℚ) ^ (n - 1) *
    ((-1 : ℚ) ^ (n * (n - 1) / 2) * (1 / (n : ℚ)))

private theorem square_scale (m : ℕ) (hm : Odd m) : IsSquare (scale (m^2)) := by
  obtain ⟨k, hk⟩ := hm
  have he : m^2 - 1 = 4 * (k^2 + k) := by
    have : m^2 = 4 * (k^2 + k) + 1 := by rw [hk]; ring
    omega
  have hsign : Even (m^2 * (m^2 - 1) / 2) := by
    rw [he, show m^2 * (4 * (k^2 + k)) = 4 * (m^2 * (k^2 + k)) by ring]
    exact ⟨m^2 * (k^2 + k), by omega⟩
  unfold scale
  rw [hsign.neg_one_pow, one_mul]
  refine IsSquare.mul ?_ ?_
  · refine ⟨(denominator (m^2) : ℚ) ^ (2 * (k^2 + k)), ?_⟩
    rw [← pow_add, he, show 2 * (k^2 + k) + 2 * (k^2 + k) = 4 * (k^2 + k) by omega]
  · exact (show IsSquare (1 : ℚ) from ⟨1, by simp⟩).div
      ⟨(m : ℚ), by rw [Nat.cast_pow, pow_two]⟩

private theorem private_prime {ι : Type*} (s : Finset ι) (R : ι → ℤ)
    (i : ι) (hi : i ∈ s) {p z : ℤ} (hp : Prime p) (hz : ¬ p ∣ z)
    (h1 : p ∣ R i) (h2 : ¬ p^2 ∣ R i)
    (hoff : ∀ j ∈ s, j ≠ i → ¬ p ∣ R j) :
    ¬ IsSquare (z * ∏ j ∈ s, R j) := by
  classical
  let B := z * ∏ j ∈ s.erase i, R j
  have hB : ¬ p ∣ B := by
    intro h
    obtain ⟨j, hj, hd⟩ := (hp.dvd_finsetProd_iff R).mp ((hp.dvd_or_dvd h).resolve_left hz)
    exact hoff j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1 hd
  rw [← s.mul_prod_erase R hi, mul_left_comm]
  change ¬ IsSquare (R i * B)
  obtain ⟨a, ha⟩ := h1
  have hpa : ¬ p ∣ a := by
    intro h
    exact h2 (by rw [ha, pow_two]; exact mul_dvd_mul_left p h)
  rw [ha, mul_assoc]
  rintro ⟨v, hv⟩
  have hd : p ∣ v := hp.dvd_of_dvd_pow (n := 2) (by rw [pow_two, ← hv]; exact dvd_mul_right _ _)
  have hdiv : p * p ∣ p * (a * B) := by rw [hv]; exact mul_dvd_mul hd hd
  exact (hp.dvd_or_dvd ((mul_dvd_mul_iff_left hp.ne_zero).mp hdiv)).elim hpa hB

/-- One private prime on a chosen subfamily suffices. The twist can be
any integer not divisible by that prime, including a nonzero signed unit. -/
theorem nonsquare_twist {ι : Type*} (s : Finset ι) (m : ι → ℕ)
    (hodd : ∀ j ∈ s, Odd (m j)) (i : ι) (hi : i ∈ s)
    {p z : ℤ} (hp : Prime p) (hz : ¬ p ∣ z)
    (h1 : p ∣ conductorProduct ((m i)^2)) (h2 : ¬ p^2 ∣ conductorProduct ((m i)^2))
    (hoff : ∀ j ∈ s, j ≠ i → ¬ p ∣ conductorProduct ((m j)^2)) :
    ¬ IsSquare ((z : ℚ) * ∏ j ∈ s, (Yamamura.truncatedLog ((m j)^2)).discr) := by
  intro h
  apply private_prime s (fun j => conductorProduct ((m j)^2)) i hi hp hz h1 h2 hoff
  apply Rat.isSquare_intCast_iff.mp
  rw [Int.cast_mul, Int.cast_prod]
  have he (j : ι) (hj : j ∈ s) :
      (conductorProduct ((m j)^2) : ℚ) =
      scale ((m j)^2) * (Yamamura.truncatedLog ((m j)^2)).discr := by
    have hpos : 0 < m j := by obtain ⟨_, heq⟩ := hodd j hj; omega
    rw [conductorProduct_eq_actual_discriminant (pow_pos hpos 2)]
    exact (mul_assoc _ _ _).symm
  rw [Finset.prod_congr rfl he, Finset.prod_mul_distrib, mul_left_comm]
  exact (Finset.isSquare_prod _ (fun j hj => square_scale (m j) (hodd j hj))).mul h

/-- If the prime divisibility matrix is diagonal with simple diagonal
entries then every nonempty subproduct of the discriminants is nonsquare. -/
theorem independent {ι : Type*} (m : ι → ℕ) (p : ι → ℤ)
    (hodd : ∀ j, Odd (m j)) (hp : ∀ j, Prime (p j))
    (h1 : ∀ j, p j ∣ conductorProduct ((m j)^2))
    (h2 : ∀ j, ¬ (p j)^2 ∣ conductorProduct ((m j)^2))
    (hoff : ∀ i j, j ≠ i → ¬ p i ∣ conductorProduct ((m j)^2))
    (s : Finset ι) (hs : s.Nonempty) :
    ¬ IsSquare (∏ j ∈ s, (Yamamura.truncatedLog ((m j)^2)).discr) := by
  obtain ⟨i, hi⟩ := hs
  simpa only [Int.cast_one, one_mul] using
    nonsquare_twist s m (fun j _ => hodd j) i hi (hp i) (hp i).not_dvd_one
      (h1 i) (h2 i) (fun j _ hj => hoff i j hj)

end Yamamura.Research.PrivateDegreeRank
