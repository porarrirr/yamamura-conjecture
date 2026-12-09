module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Candidate: elementary consumer of the bounded primary-part CRT certificate.
No analytic or discriminant conclusions are claimed formal. -/

namespace Yamamura.Research.AllBandPowerGap

public theorem excluded_of_bounded_primary_part
    (a M q B m p e : ℕ)
    (haPos : 0 < a) (hq : Nat.Prime q) (hp : Nat.Prime p)
    (hm : m ≤ M) (hqM : M < q) (ha : q ∣ a)
    (hbound : ∀ t : ℕ, q ^ t ∣ a → q ^ t < B)
    (hsize : M * B ≤ a) :
    a ≠ m * p ^ e := by
  intro heq
  have hmPos : 0 < m := by
    by_contra h
    have hz : m = 0 := by omega
    simp [hz] at heq
    omega
  have hMPos : 0 < M := lt_of_lt_of_le hmPos hm
  have hdiv : q ∣ m * p ^ e := by simpa only [heq] using ha
  rcases hq.dvd_mul.mp hdiv with hqm | hpow
  · have hle := Nat.le_of_dvd hmPos hqm
    omega
  · have hqp : q ∣ p := hq.dvd_of_dvd_pow hpow
    rcases (Nat.dvd_prime hp).mp hqp with h | h
    · have := hq.two_le
      omega
    · subst p
      have hd : q ^ e ∣ a := ⟨m, by simpa only [Nat.mul_comm] using heq⟩
      have ht := hbound e hd
      have hh : m * q ^ e < M * B := calc
        m * q ^ e ≤ M * q ^ e := Nat.mul_le_mul_right _ hm
        _ < M * B := Nat.mul_lt_mul_of_pos_left ht hMPos
      omega

end Yamamura.Research.AllBandPowerGap
