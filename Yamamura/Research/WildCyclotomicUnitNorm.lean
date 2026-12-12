import Mathlib

namespace Yamamura.Research.WildCyclotomicUnitNorm

/-- Elementary finite-field norm exponent core: the wild ramification
index is a multiple of the order of the rational residue-field group. -/
theorem wild_unit_residue {M : Type*} [Monoid M] (u : M) (d e : ℕ)
    (hu : u ^ d = 1) (hd : d ∣ e) : u ^ e = 1 := by
  obtain ⟨k, hk⟩ := hd
  rw [hk, pow_mul, hu, one_pow]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hard_degree_arithmetic :
    Nat.Prime 7129 ∧ (21387 : ℕ) = 3 * 7129 ∧
    21387 ^ 2 = 457403769 ∧
    3 * 2^28 ≤ 2 * (21387 : ℕ)^2 ∧
    4 * (21387 : ℕ)^2 < 7 * 2^28 ∧
    7129^2 ≤ (21387 : ℕ)^2 ∧ (21387 : ℕ)^2 < 7129^3 ∧
    (21387 : ℕ)^2 / 7129^2 = 9 := by decide

def h9 (x : ZMod 7129) : ZMod 7129 :=
  x + 3565*x^2 + 4753*x^3 + 5347*x^4 + 1426*x^5 +
    5941*x^6 + 2037*x^7 + 6238*x^8 + 6337*x^9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hard_residue_arithmetic :
    (1726 : ZMod 7129)^9 = 1 ∧ (1726 : ZMod 7129)^3 ≠ 1 ∧
    h9 1 = 0 ∧
    h9 (1726^1) = 7077 ∧ h9 (1726^2) = 889 ∧
    h9 (1726^3) = 2463 ∧ h9 (1726^4) = 7122 ∧
    h9 (1726^5) = 2154 ∧ h9 (1726^6) = 5856 ∧
    h9 (1726^7) = 5436 ∧ h9 (1726^8) = 4649 ∧
    (7077 : ZMod 7129)*889*2463*7122*2154*5856*5436*4649 = 2860 ∧
    (2860 : ZMod 7129)^3564 = -1 := by decide


/-- Exact replay dimensions for the hard-control certificate. -/
theorem replay_dimensions :
    1 + 8 + 1 + 1 + 1 = 12 := by
  rfl

end Yamamura.Research.WildCyclotomicUnitNorm
