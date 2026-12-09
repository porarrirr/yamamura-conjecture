module

public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

/-! First elementary step of the exterior-norm argument.
    Kernel-checked elementary step. -/

namespace Yamamura

public theorem fixedBand_coprime_powers {G : Type*} [Group G] (x : G)
    {n k : ℕ} (hn : x ^ n = 1) (hk : x ^ k = 1)
    (hc : Nat.Coprime n k) : x = 1 := by
  have hd : orderOf x ∣ Nat.gcd n k :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hn) (orderOf_dvd_of_pow_eq_one hk)
  rw [hc.gcd_eq_one] at hd
  have h1 : orderOf x = 1 := Nat.dvd_one.mp hd
  simpa [h1] using pow_orderOf_eq_one x

end Yamamura
