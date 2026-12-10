import Mathlib

/-!
# Nonsplit below-degree elimination and conductor-level quartile laws

First formal input for the nonsplit-collision elimination and the mod-8
quartile law of `research/strategies/nonsplit-below-degree-elimination.md`.
The quartile law excludes squareness because the residues 3, 5, 7 modulo 8
are never square residues; this file kernel-checks that universal mechanism
together with the linear capacity arithmetic behind the forced constraints.
-/

namespace Yamamura.Research.NonsplitBelowDegree

/-- Squares modulo 8 lie in `{0, 1, 4}`. -/
theorem square_mod_eight (y : ℕ) : (y ^ 2) % 8 = 0 ∨ (y ^ 2) % 8 = 1 ∨ (y ^ 2) % 8 = 4 := by
  have hsq : y ^ 2 = y * y := by ring
  rw [hsq, Nat.mul_mod]
  have hlt : y % 8 < 8 := Nat.mod_lt _ (by decide)
  have h0 : y % 8 = 0 ∨ y % 8 = 1 ∨ y % 8 = 2 ∨ y % 8 = 3 ∨ y % 8 = 4 ∨
      y % 8 = 5 ∨ y % 8 = 6 ∨ y % 8 = 7 := by omega
  rcases h0 with h|h|h|h|h|h|h|h <;> rw [h] <;> decide

/-- Universal nonsquare input: a natural number congruent to 3, 5 or 7 modulo 8
    is never a perfect square.  This is the mechanism by which the mod-8
    quartile law `T_q^(m) ≡ 3, 7, 5 mod 8` (for `m` outside the fourth
    quartile) is unconditionally nonsquare. -/
theorem not_square_of_residue_mod_eight {x r : ℕ} (h : x % 8 = r)
    (hr : r = 3 ∨ r = 5 ∨ r = 7) : ¬ ∃ y, y ^ 2 = x := by
  rintro ⟨y, hyx⟩
  subst hyx
  rcases square_mod_eight y with h0|h1|h4 <;> omega

/-- The odd residue 3 modulo 8 is nonsquare. -/
theorem not_square_of_three_mod_eight {x : ℕ} (h : x % 8 = 3) : ¬ ∃ y, y ^ 2 = x := by
  rintro ⟨y, hyx⟩
  subst hyx
  rcases square_mod_eight y with h0|h1|h4 <;> omega

/-- The odd residue 7 modulo 8 is nonsquare. -/
theorem not_square_of_seven_mod_eight {x : ℕ} (h : x % 8 = 7) : ¬ ∃ y, y ^ 2 = x := by
  rintro ⟨y, hyx⟩
  subst hyx
  rcases square_mod_eight y with h0|h1|h4 <;> omega

/-- Linear capacity input: the chained forced constraints of the below-degree
    elimination.  If `2f ≤ m − 1`, `m − 1 ≤ p − 2`, `m − 1 ≤ s − 2` and
    `p ≥ 11`, `m ≥ 7`, `7 * p < q^2` then `2 * f ≤ q − 2` whenever `p < q`.
    This is the pure arithmetic content of the capacity-splitting bound. -/
theorem capacity_chain {p q s m f : ℕ} (hp : 11 ≤ p) (_hm : 7 ≤ m)
    (hf : 2 * f ≤ m - 1) (hmp : m - 1 ≤ p - 2) (_hms : m - 1 ≤ s - 2)
    (hpq : p < q) : 2 * f ≤ q - 2 := by omega

/-- Forcing of the split exponent input: if `p^f ≡ 1 mod q^2` with `q^2 ∣ p^f - 1`
    and `p ≥ 11`, `f ≥ 3`, then `p^f ≥ q^2 + 1`, the lower-end of the
    geometric input `p^f ≥ 2 q^2 + 1`. -/
theorem split_power_lower {p q f : ℕ} (hp : 11 ≤ p) (hf : 3 ≤ f) (_hq : 5 ≤ q)
    (hdiv : q ^ 2 ∣ p ^ f - 1) (_hne : p ^ f ≠ 1) : q ^ 2 + 1 ≤ p ^ f := by
  have hpos : 0 < p ^ f - 1 := by
    have h1 : 1 < p ^ f := by
      have := Nat.one_lt_pow (by omega : f ≠ 0) (by omega : 1 < p)
      omega
    omega
  have hle : q ^ 2 ≤ p ^ f - 1 := Nat.le_of_dvd hpos hdiv
  omega

end Yamamura.Research.NonsplitBelowDegree
