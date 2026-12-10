import Mathlib.Tactic
import Mathlib.Data.Nat.Factorization.Basic

namespace Yamamura.Research.AngularCollisionCap

/-- Two coprime retained blocks carry two distinct odd prime exponents if
the outside sector only adds even exponents at those primes. -/
theorem distinct_upper_witnesses {A B C r s : ℕ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hC : C ≠ 0) (hAB : A.Coprime B) (hr : r.Prime)
    (hAr : Odd (A.factorization r)) (hBs : Odd (B.factorization s))
    (hCr : Even (C.factorization r)) (hCs : Even (C.factorization s)) :
    r ≠ s ∧ Odd ((A * B * C).factorization r) ∧
      Odd ((A * B * C).factorization s) := by
  have ha : r ∣ A := by
    by_contra hn
    simp [Nat.factorization_eq_zero_of_not_dvd hn] at hAr
  have hb : s ∣ B := by
    by_contra hn
    simp [Nat.factorization_eq_zero_of_not_dvd hn] at hBs
  have disj : ∀ p : ℕ, p.Prime → p ∣ A → p ∣ B → False := by
    intro p hp hpa hpb
    exact hp.not_dvd_one (hAB.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
  have hBs' : ¬ r ∣ B := fun hd => disj r hr ha hd
  have hs : s.Prime := by
    by_contra hh
    simp [Nat.factorization_eq_zero_of_not_prime _ hh] at hBs
  have hAr' : ¬ s ∣ A := fun hd => disj s hs hd hb
  have he : r ≠ s := fun h => hBs' (h ▸ hb)
  rw [Nat.factorization_mul (mul_ne_zero hA hB) hC, Nat.factorization_mul hA hB]
  simp only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hBs',
    Nat.factorization_eq_zero_of_not_dvd hAr', add_zero, zero_add]
  exact ⟨he, hAr.add_even hCr, hBs.add_even hCs⟩

/-- The two strict-Q3 conductor-3/9 unit characters, before and after the
certified removal of 13 and 19 from the conductor-3 norm. -/
theorem square327_arithmetic :
    6 * 65536 ≤ 4 * 327^2 ∧ 4 * 327^2 < 7 * 65536 ∧
    (58 : ZMod 109) = 2 * 13 * 19 ∧
    (2 : ZMod 109)^54 = -1 ∧ (69 : ZMod 109)^54 = -1 ∧
    ((2 * 69 : ZMod 109))^54 = 1 ∧
    (2 : ZMod 109)^27 = 33 ∧ (69 : ZMod 109)^27 = 33 := by decide

end Yamamura.Research.AngularCollisionCap
