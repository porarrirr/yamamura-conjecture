import Mathlib.Tactic.Ring

namespace Yamamura.Research.CubicCheckpointOrder

/-- Compute the mixed term first, then the cubes in the order in which
their source vectors will be released by the replay. -/
def terms {R : Type*} [CommRing R] (a b c z : R) : List R :=
  [-(3 * (z * (a * b * c))), a^3, z * b^3, z^2 * c^3]

/-- The repeated fold computes the cubic norm expression over any commutative
ring. In particular the modulus need not be prime. -/
theorem end_value {R : Type*} [CommRing R] (a b c z : R) :
    (terms a b c z).foldl (· + ·) 0 =
      a^3 + z * b^3 + z^2 * c^3 - 3 * z * a * b * c := by
  simp only [terms, List.foldl_cons, List.foldl_nil]
  ring

/-- Resuming at any term counter in a stage gives the identical accumulator
to running all four terms without interruption. -/
theorem resume {R : Type*} [CommRing R] (a b c z : R) (k : ℕ) :
    let t := terms a b c z
    (t.drop k).foldl (· + ·) ((t.take k).foldl (· + ·) 0) =
      a^3 + z * b^3 + z^2 * c^3 - 3 * z * a * b * c := by
  dsimp
  rw [← List.foldl_append, List.take_append_drop, end_value]

/-- After the first cube, the remaining list does not depend on its source. -/
theorem release_a {R : Type*} [CommRing R] (a a' b c z : R) :
    (terms a b c z).drop 2 = (terms a' b c z).drop 2 := rfl

/-- After the second cube, the remaining list does not depend on its source. -/
theorem release_b {R : Type*} [CommRing R] (a b b' c z : R) :
    (terms a b c z).drop 3 = (terms a b' c z).drop 3 := rfl

end Yamamura.Research.CubicCheckpointOrder
