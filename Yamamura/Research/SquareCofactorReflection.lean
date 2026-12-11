module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Primality.Lucas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Yamamura.Research.SquareCofactorReflection

/-- Reflection of a single pair from the middle of a complete residue block. -/
theorem reciprocal_pair (p m j : ℚ)
    (hl : p * m + j ≠ 0) (hr : p * (m + 1) - j ≠ 0) :
    (p * m + j)⁻¹ + (p * (m + 1) - j)⁻¹ =
      p * (2 * m + 1) / ((p * m + j) * (p * (m + 1) - j)) := by
  field_simp
  ring

/-- A centered odd step has an even discrete antiderivative at integer arguments. -/
theorem discrete_antiderivative_reflection {R : Type*} [AddCommGroup R]
    (B S : ℤ → R) (hstep : ∀ z, B (z + 1) - B z = S z)
    (hs : ∀ z, S (-z - 1) = -S z) (m : ℕ) :
    B (-(m : ℤ)) = B (m : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpos := hstep (m : ℤ)
    have hneg := hstep (-(m : ℤ) - 1)
    rw [hs, show -(m : ℤ) - 1 + 1 = -(m : ℤ) by ring, ih] at hneg
    have h := congrArg₂ (· + ·) hneg hpos
    simp only [neg_add_cancel] at h
    have hh : B (-(m : ℤ) - 1) = B ((m : ℤ) + 1) := by
      apply Eq.symm
      apply sub_eq_zero.mp
      calc
        B ((m : ℤ) + 1) - B (-(m : ℤ) - 1) = _ := by
          symm
          exact (show B (m : ℤ) - B (-(m : ℤ) - 1) +
            (B ((m : ℤ) + 1) - B (m : ℤ)) =
            B ((m : ℤ) + 1) - B (-(m : ℤ) - 1) by abel)
        _ = 0 := h
    rw [Nat.cast_succ, show -((m : ℤ) + 1) = -(m : ℤ) - 1 by ring, hh]

/-- Unit denominator expansion at precision three. -/
theorem inverse_quadratic {R : Type*} [CommRing R]
    (p m j u : R) (hu : j * u = 1) (hp : p ^ 3 = 0) :
    (j + p * m) * (u - p * m * u ^ 2 + p ^ 2 * m ^ 2 * u ^ 3) = 1 := by
  linear_combination (1 - p * m * u + p ^ 2 * m ^ 2 * u ^ 2) * hu +
    m ^ 3 * u ^ 3 * hp

/-- The full-block recurrence collapses to a square at precision three. -/
theorem row_sum {R : Type*} [CommRing R] (p h s₂ s₃ : R)
    (h₂ : p * s₂ = -2 * h) (h₃ : p ^ 2 * s₃ = 0) (m : ℕ) :
    (∑ i ∈ Finset.range m, (h - p * (i : R) * s₂ + p ^ 2 * (i : R) ^ 2 * s₃)) =
      (m : R) ^ 2 * h := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    linear_combination -(m : R) * h₂ + (m : R) ^ 2 * h₃

/-- A center of depth two or three turns on exactly one pure wild layer. -/
theorem one_pure_layer (a u : ℕ) (ha : 1 ≤ a) (h₂ : 2 ≤ u) (h₄ : u < 4) :
    min a (u / 2) = 1 := by omega


structure CentreAnchor where
  p : ℕ
  m : ℕ
  h : ℕ
  u : ℕ
  a : ℕ
  k : ℕ

/-- The unit signs and Q3 anchors from the exact norm replay, separated from the norm calculation. -/
def anchors : List CentreAnchor :=
  [ ⟨397, 361, 22232, 358, 1, 25⟩,
    ⟨439, 225, 53119, 407, 5, 95⟩,
    ⟨7129, 9, 37733797, 2860, 1, 28⟩,
    ⟨8231, 1681, 43262136, 6771, 1, 36⟩,
    ⟨10949, 6889, 15306702, 7390, 1, 39⟩,
    ⟨24061, 19321, 35634341, 15364, 4, 130⟩,
    ⟨29017, 3721, 562204375, 25708, 6, 189⟩,
    ⟨29021, 1369, 503340224, 21875, 2, 69⟩,
    ⟨30869, 11025, 308226965, 8955, 4, 132⟩,
    ⟨41953, 32761, 944320077, 37953, 1, 45⟩,
    ⟨47137, 47089, 944531206, 6595, 2, 77⟩,
    ⟨48197, 33489, 527371574, 18001, 5, 170⟩,
    ⟨59123, 51529, 2125353604, 24731, 3, 110⟩,
    ⟨59441, 707826025, 1964227845, 19759, 6, 219⟩ ]

def certify (z : CentreAnchor) : Bool :=
  let n := z.m * z.p ^ (2 * z.a)
  z.h % z.p == 0 && z.h % (z.p^2) != 0 &&
    Mathlib.Tactic.Primality.powMod z.u ((z.p - 1)/2) z.p == z.p - 1 &&
    decide (6 * 2^z.k ≤ 4*n ∧ 4*n < 7 * 2^z.k)

theorem anchors_checked : anchors.all certify = true := by decide +kernel

/-- Independently compute the center at 19 squared using Euler modular inverses. -/
def centre397 : ℕ :=
  ((List.range 361).map fun j =>
      Mathlib.Tactic.Primality.powMod (j+1) (397*396-1) (397^2)).sum % (397^2)

set_option maxHeartbeats 4000000 in
theorem centre397_checked : centre397 = 22232 := by decide +kernel

end Yamamura.Research.SquareCofactorReflection
