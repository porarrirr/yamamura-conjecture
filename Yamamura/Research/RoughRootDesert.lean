module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Ring.Divisibility.Basic
public import Mathlib.Tactic.Ring

public section

namespace Yamamura.Research.RoughRootDesert

/-- Adjoining the small-prime periods to the negative CRT class
keeps the same square exponent as a positive CRT class. -/
theorem square_period (q d : ℤ) (h : d ∣ q+1) : d ∣ q^2-1 := by
  have E : q^2-1 = (q-1)*(q+1) := by ring
  rw [E]
  exact dvd_mul_of_dvd_right h _

/-- Main divisors for q squared at the two signs. -/
theorem square_plus_mask (k q : ℤ) (h : k+1 ∣ q+1) : k+1 ∣ k*q^2+1 := by
  have E : k*q^2+1 = (k+1)+k*(q-1)*(q+1) := by ring
  rw [E]
  exact dvd_add dvd_rfl (dvd_mul_of_dvd_right h _)

theorem square_minus_mask (k q : ℤ) (h : k-1 ∣ q+1) : k-1 ∣ k*q^2-1 := by
  have E : k*q^2-1 = (k-1)+k*(q-1)*(q+1) := by ring
  rw [E]
  exact dvd_add dvd_rfl (dvd_mul_of_dvd_right h _)

/-- The two masks exchange signs at the lower conductor. -/
theorem linear_plus_mask (k q : ℤ) (h : k-1 ∣ q+1) : k-1 ∣ k*q+1 := by
  have E : k*q+1 = k*(q+1)-(k-1) := by ring
  rw [E]
  exact dvd_sub (dvd_mul_of_dvd_right h _) dvd_rfl

theorem linear_minus_mask (k q : ℤ) (h : k+1 ∣ q+1) : k+1 ∣ k*q-1 := by
  have E : k*q-1 = k*(q+1)-(k+1) := by ring
  rw [E]
  exact dvd_sub (dvd_mul_of_dvd_right h _) dvd_rfl

/-- Those same masks supply proper divisors in the two ordinary
square-conductor residue classes (the k=2 minus guard is separate). -/
theorem not_prime_square_plus (k q : ℕ) (hk : 2 ≤ k) (hq : 2 ≤ q)
    (h : k+1 ∣ q+1) : ¬(k*q^2+1).Prime := by
  intro hp
  have hd : k+1 ∣ k*q^2+1 := by
    exact_mod_cast square_plus_mask (k:ℤ) q (by exact_mod_cast h)
  have H : k+1 < k*q^2+1 := by
    have hq2 : 1 < q^2 := by
      have hm : 4 ≤ q*q := Nat.mul_le_mul hq hq
      simpa only [pow_two] using (show 1 < q*q by omega)
    have h := Nat.mul_lt_mul_of_pos_left hq2 (by omega : 0 < k)
    simp only [Nat.mul_one] at h
    omega
  rcases (Nat.dvd_prime hp).mp hd with e | e <;> omega

theorem not_prime_square_minus (k q p : ℕ) (hk : 4 ≤ k) (hq : 2 ≤ q)
    (hp0 : p+1 = k*q^2) (h : k-1 ∣ q+1) : ¬p.Prime := by
  have eq1 : ((k-1:ℕ):ℤ) = (k:ℤ)-1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ k)
  have eq2 : (p:ℤ) = (k:ℤ)*(q:ℤ)^2-1 := by
    have H := congrArg (fun t : ℕ => (t:ℤ)) hp0
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one] at H
    omega
  have hd : k-1 ∣ p := by
    apply Int.ofNat_dvd.mp
    rw [eq1,eq2]
    apply square_minus_mask
    rw [← eq1]
    exact_mod_cast h
  have hq2 : 1 < q^2 := by
    have hm : 4 ≤ q*q := Nat.mul_le_mul hq hq
    simpa only [pow_two] using (show 1 < q*q by omega)
  have hmul := Nat.mul_lt_mul_of_pos_left hq2 (by omega : 0 < k)
  simp only [Nat.mul_one] at hmul
  intro hp
  rcases (Nat.dvd_prime hp).mp hd with e | e <;> omega

/-- If all small odd primes miss s and 4 does not divide s, then
the only small positive divisors of s are 1 and 2. -/
theorem rough_order (s f K : ℕ) (hs : ¬4 ∣ s) (hf : f ∣ s)
    (hb : f ≤ K) (hmiss : ∀ l : ℕ, l.Prime → l ≠ 2 → l ≤ K → ¬l ∣ s) :
    f = 1 ∨ f = 2 := by
  have only_two {u : ℕ} (hu : u ∣ s) (hK : u ≤ K) (hu1 : u ≠ 1) : 2 ∣ u := by
    have hp := Nat.minFac_prime hu1
    have hdiv : u.minFac ∣ u := Nat.minFac_dvd u
    by_cases h2 : u.minFac = 2
    · simpa [h2] using hdiv
    · have hpos : 0 < u := by
        by_contra hh
        have he : u=0 := by omega
        rw [he] at hu
        exact hs (dvd_trans (by simp) hu)
      have hlim : u.minFac ≤ K := (Nat.le_of_dvd hpos hdiv).trans hK
      exact (hmiss _ hp h2 hlim (dvd_trans hdiv hu)).elim
  by_cases he : f = 1
  · exact Or.inl he
  · right
    obtain ⟨u, hu⟩ := only_two hf hb he
    have huD : u ∣ s := dvd_trans ⟨2,by simpa [Nat.mul_comm] using hu⟩ hf
    have huK : u ≤ K := by omega
    by_contra hf2
    have hu1 : u ≠ 1 := by intro hu1; exact hf2 (by simp [hu,hu1])
    obtain ⟨v,hv⟩ := only_two huD huK hu1
    have four : 4 ∣ f := ⟨v, by rw [hu,hv]; omega⟩
    exact hs (dvd_trans four hf)

end Yamamura.Research.RoughRootDesert
