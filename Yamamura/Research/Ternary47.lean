module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic

/-! # Two arithmetic steps for degrees (47 · 3^a)^2 -/

public section
namespace Yamamura.Research.Ternary47

/-- Multiplying the degree-three harmonic sum at the lift 22 by 6
gives 65 modulo 169. The product of all other factors is a unit.
These two evaluation hypotheses suffice to certify exact valuation one. -/
theorem single_contact {N y c z : ℕ} (hc : ¬13 ∣ c) (hz : ¬13 ∣ z)
    (he : 6*y ≡ c*(6*22 + 3*22^2 + 2*22^3) [MOD 169])
    (hn : N ≡ y*z [MOD 169]) : 13 ∣ N ∧ ¬169 ∣ N := by
  have hv : 6*22 + 3*22^2 + 2*22^3 ≡ 65 [MOD 169] := by decide
  have hy := he.trans (hv.mul_left c)
  have ht := (hn.mul_left 6)
  rw [← Nat.mul_assoc] at ht
  have heq := ht.trans (hy.mul_right z)
  rw [Nat.mul_comm c 65, Nat.mul_assoc 65 c z] at heq
  have hu : ¬13 ∣ c*z := fun h =>
    ((show Nat.Prime 13 by decide).dvd_mul.mp h).elim hc hz
  unfold Nat.ModEq at heq
  omega

/-- Remove the power of 3 from the coefficient before using this test.
The period supplies a proper divisor of the putative split prime. -/
theorem composite {p A h t : ℕ}
    (hp : p = 1 + A*3^t) (hc : Nat.Coprime 3 (3^h + A))
    (hl : 1 < 3^h + A) (hu : 3^h + A < p)
    (hr : 3^(h+t) ≡ 1 [MOD 3^h + A]) : ¬p.Prime := by
  have he := (hr.mul_left A).add_left (3^h)
  rw [Nat.mul_one, pow_add, ← Nat.mul_assoc A, Nat.mul_comm A (3^h),
    Nat.mul_assoc] at he
  have hd : 3^h + A ∣ 3^h*p := by
    rw [hp, Nat.mul_add, Nat.mul_one]
    exact (he.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
  have hz : 3^h + A ∣ p := (hc.pow_left h).symm.dvd_of_dvd_mul_left hd
  intro hpr
  have := hpr.eq_one_or_self_of_dvd _ hz
  omega

end Yamamura.Research.Ternary47
