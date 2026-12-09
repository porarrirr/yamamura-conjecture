module

public import Mathlib

/-! Elementary finite core of the sparse-character estimate.
    Candidate only: no claim of verification of the analytic or Smith bridges. -/

namespace Yamamura.Research.SparseLocalCharacterMass

open scoped BigOperators

public theorem finite_character_minorant (I : Finset ℕ) (bad : ℕ → Bool)
    (chi : ℕ → ℤ)
    (hmin : ∀ m ∈ I, -1 ≤ chi m)
    (hgood : ∀ m ∈ I, bad m = false → 1 ≤ chi m) :
    (∑ m ∈ I, (if bad m then (-1 : ℤ) else 1)) ≤
      ∑ m ∈ I, chi m := by
  apply Finset.sum_le_sum
  intro m hm
  cases hb : bad m with
  | false => simpa [hb] using hgood m hm hb
  | true => simpa [hb] using hmin m hm

public theorem cut_mass_of_dvd (K W C : ℕ)
    (hpos : 0 < W * C) (hdvd : K ∣ W * C) :
    K ≤ W * C :=
  Nat.le_of_dvd hpos hdvd


/-- Exact hard-degree scales of the two actual controls. -/
public theorem actual_control_hard_dimensions :
    5 ^ 2 = 25 ∧
    3 * 2 ^ 3 ≤ 25 ∧ 25 < 7 * 2 ^ 2 ∧
    7 ^ 2 = 49 ∧
    3 * 2 ^ 4 ≤ 49 ∧ 49 < 7 * 2 ^ 3 := by
  exact ⟨rfl, by decide, by decide, rfl, by decide, by decide⟩

/-- Exact replay dimensions. -/
public theorem replay_dimensions :
    200 + 500 + 4 = 704 := by
  rfl

end Yamamura.Research.SparseLocalCharacterMass
