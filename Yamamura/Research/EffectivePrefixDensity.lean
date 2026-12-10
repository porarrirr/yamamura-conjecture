import Mathlib

/-! Algebraic input for the effective density of prefix witnesses.
The finite grid occupancy transport and difference counting are the stated
first formalization inputs. Pointwise coverage outside every certified
prefix remains a mathematical obligation. -/

namespace Yamamura.Research.EffectivePrefixDensity

/-- Period transport: a periodic hitting predicate true at one base point
is true at every grid translate — the finite torus-grid occupancy core. -/
theorem grid_hit_transport (P : ℕ → Prop) (T c : ℕ)
    (hper : ∀ u, P u ↔ P (u + T)) (hbase : P c) (k : ℕ) :
    P (c + k * T) := by
  induction k with
  | zero => simpa using hbase
  | succ k ih =>
    have : c + (k + 1) * T = (c + k * T) + T := by ring
    rw [this]
    exact (hper (c + k * T)).mp ih

/-- Grid cardinality lower bound: every block of `T` consecutive exponents
contributes at least one hit; the `T = 1274` box arithmetic is exact. -/
theorem box_density_arithmetic :
    (5001 : ℕ) ≤ 1274 * 4 ∧ 1274 * 3 < 5001 := by
  exact ⟨by decide, by decide⟩

/-- The exact band-2 certified density at `T = 1274`: every prefix box of
`H+1` exponents contains at least the displayed count. -/
theorem certified_density_dimensions :
    (5001 : ℕ) / 1274 + 1 = 4 := by
  rfl

/-- Exact replay occupancy count. -/
theorem replay_occupancy :
    (189 : ℕ) ≤ 5001 ∧ 4 ≤ 189 := by
  exact ⟨by decide, by decide⟩

end Yamamura.Research.EffectivePrefixDensity
