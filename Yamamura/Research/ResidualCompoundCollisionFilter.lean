import Mathlib

namespace Yamamura.Research.ResidualCompoundCollisionFilter

/-- Elementary power-image core; the finite cyclic subgroup and actual
harmonic compound-matrix bridge remain to be formalized. -/
theorem image_power_bound {R : Type*} [Monoid R] (a : R)
    (g h d u v : ℕ) (hg : g = d * u) (hh : h = d * v)
    (ha : a ^ g = 1) : (a ^ h) ^ u = 1 := by
  calc
    (a ^ h) ^ u = a ^ (h * u) := (pow_mul a h u).symm
    _ = a ^ (g * v) := by rw [hg, hh]; congr 1 <;> ac_rfl
    _ = (a ^ g) ^ v := pow_mul a g v
    _ = 1 := by simp [ha]

end Yamamura.Research.ResidualCompoundCollisionFilter
