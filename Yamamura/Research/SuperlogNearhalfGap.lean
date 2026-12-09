module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Elementary covering lemma; kernel-checked elementary component.
The analytic CRT and local square assertions are not claimed formal. -/

namespace Yamamura.Research.SuperlogNearhalfGap

public theorem covered_offset_not_prime
    (s k p q : ℕ) (heq : s * s = 2 * p + k)
    (hq : Nat.Prime q) (hq2 : 2 < q)
    (hcover : q ∣ s * s - k) (hsmall : q < p) :
    ¬ Nat.Prime p := by
  intro hp
  have hsub : s * s - k = 2 * p := by omega
  rw [hsub] at hcover
  rcases hq.dvd_mul.mp hcover with htwo | hprime
  · have hle := Nat.le_of_dvd (by decide : 0 < 2) htwo
    omega
  · rcases (Nat.dvd_prime hp).mp hprime with h | h
    · omega
    · omega

end Yamamura.Research.SuperlogNearhalfGap
