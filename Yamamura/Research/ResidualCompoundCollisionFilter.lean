import Mathlib

namespace Yamamura.Research.ResidualCompoundCollisionFilter

/-- Elementary power-image core; the finite cyclic subgroup and actual
harmonic compound-matrix bridge remain to be formalized. -/
theorem image_power_bound {R : Type*} [Monoid R] (a : R)
    (g h d u v : ℕ) (hg : g = d * u) (hh : h = d * v)
    (ha : a ^ g = 1) : (a ^ h) ^ u = 1 := by
  calc
    (a ^ h) ^ u = a ^ (h * u) := (pow_mul a h u).symm
    _ = a ^ (g * v) := by rw [hg, hh]; ring
    _ = (a ^ g) ^ v := pow_mul a g v
    _ = 1 := by simp [ha]


/-- Exact strict subgroup control dimensions. -/
theorem strict_subgroup_control_dimensions :
    Nat.gcd 15 336 = 3 ∧ Nat.gcd 3 6 = 3 ∧ 3 / 3 = 1 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Exact hard `n=25,p=751` control dimensions. -/
theorem hard25_control_dimensions :
    5 ^ 2 = 25 ∧ 3 * 2 ^ 3 ≤ 25 ∧ 25 < 7 * 2 ^ 2 ∧
    249 * 751 = 186999 := by
  exact ⟨rfl, by decide, by decide, rfl⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    136 + 6 + 6 + 1 + 1 = 150 := by
  rfl

end Yamamura.Research.ResidualCompoundCollisionFilter
