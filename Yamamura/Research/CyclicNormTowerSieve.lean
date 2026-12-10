import Mathlib

/-! Algebraic input for the batched cyclic norm tower sieve.
The norm tower telescoping and CRT coprimality splitting are the
kernel-checkable core. Finding the marked prime or excluding its
complementary collision remains a mathematical obligation. -/

namespace Yamamura.Research.CyclicNormTowerSieve

open Finset

/-- Norm tower telescoping: the product over the full conjugate tree
factors into iterated layer products — the cyclic `189 → 63 → 21` tower
input. -/
theorem norm_tower_telescoping {M : Type*} [CommMonoid M] {ι κ : Type*}
    [DecidableEq ι] (s : Finset ι) (t : ι → Finset κ) (g : ι → κ → M) :
    ∏ i ∈ s, ∏ j ∈ t i, g i j =
      ∏ x ∈ s.sigma t, g x.1 x.2 := by
  rw [Finset.prod_sigma]

/-- CRT coprimality splitting: a pivot coprime to the product modulus is
coprime to each factor — the nonunit pivot screen input. -/
theorem crt_coprime_factor (x m n : ℕ) (h : Nat.Coprime x (m * n)) :
    Nat.Coprime x m :=
  Nat.Coprime.coprime_dvd_right (Nat.dvd_mul_right m n) h

/-- CRT coprimality join: coprime to coprime factors means coprime to
their product. -/
theorem crt_coprime_join (x m n : ℕ) (hm : Nat.Coprime x m)
    (hn : Nat.Coprime x n) : Nat.Coprime x (m * n) :=
  Nat.Coprime.mul_right hm hn

/-- Unit stability at conductor 189: the nonunit pivot criterion is
exactly failure of coprimality, so unit norm factors are invisible to
the station screen. -/
theorem unit_screen_invisible (x : ℕ) (h : Nat.Coprime x 189) :
    Nat.Coprime x 189 ∧ ¬(∃ d : ℕ, 1 < d ∧ d ∣ x ∧ d ∣ 189) := by
  refine ⟨h, fun ⟨d, hd1, hdx, hd189⟩ => ?_⟩
  have hdvd : d ∣ Nat.gcd x 189 := Nat.dvd_gcd hdx hd189
  rw [h] at hdvd
  have hd : d = 1 := Nat.dvd_one.mp hdvd
  omega

/-- Exact sieve dimensions: the two exclusion ranges and the tower
structure. -/
theorem sieve_dimensions :
    17500000 - 5000000 = 12500000 ∧ 189 = 3 * 63 ∧ 63 = 3 * 21 ∧
      64394 ≤ 468905 := by
  exact ⟨rfl, rfl, rfl, by decide⟩

end Yamamura.Research.CyclicNormTowerSieve
