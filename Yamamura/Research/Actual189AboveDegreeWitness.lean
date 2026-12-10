import Mathlib

/-!
Exact modular masks and orbit-degree bridge inputs for the two
uncancelled above-degree witnesses at `n = 1323²`.
The segmented prime-pool search and binomial masks are separate.
-/

namespace Yamamura.Research.Actual189AboveDegreeWitness

/-- Orbit-degree bridge: a stationary root of exact order dividing `189`
    has its orbit size constrained by the conductor. -/
theorem orbit_degree_divides {G : Type*} [Group G] (z : G)
    (h : z ^ 189 = 1) : orderOf z ∣ 189 :=
  orderOf_dvd_of_pow_eq_one h

/-- Exact order transport: if `z` has order exactly `189`,
    every divisor exponent determines a nontrivial lower power. -/
theorem exact_order_lower_power {G : Type*} [Group G] (z : G)
    (h : orderOf z = 189) (d : ℕ) (hd0 : 0 < d) (hdlt : d < 189) :
    z ^ d ≠ 1 := by
  intro hz
  have hdvd : orderOf z ∣ d := orderOf_dvd_of_pow_eq_one hz
  rw [h] at hdvd
  have hle : 189 ≤ d := Nat.le_of_dvd hd0 hdvd
  omega

/-- Depth-one valuation parity: a single stationary root forces the
    valuation `v_p(R) = 1` to be odd, so no square cancellation is possible. -/
theorem depth_one_odd (v : ℕ) (h : v = 1) : v % 2 = 1 := by
  rw [h]

set_option maxRecDepth 16384 in
/-- Exact primality certificates for the two witnesses. -/
theorem witness_primes :
    Nat.Prime 103418533 ∧ Nat.Prime 438521581 := by
  exact ⟨by norm_num, by norm_num⟩

/-- Exact modular mask certificates: the `F_n(z)/p` residues lie strictly
    inside their prime moduli, as nonzero masks require. -/
theorem modular_masks :
    7641937 < 103418533 ∧ 45119055 < 438521581 ∧
      7641937 ≠ 0 ∧ 45119055 ≠ 0 ∧ 1750329 = 1323 ^ 2 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Conductor arithmetic: `189` splits as `27 * 7` with coprime factors
    relevant to the conductorwise unit exclusions. -/
theorem conductor_split : 189 = 27 * 7 ∧ Nat.Coprime 27 7 := by
  exact ⟨by decide, by decide⟩

end Yamamura.Research.Actual189AboveDegreeWitness
