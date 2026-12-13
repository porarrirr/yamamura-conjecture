module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Orientation bookkeeping for the two quadratic projections

At a split prime the rows are the two place valuations of a and b.
At an inert prime repeat its unique valuation in both coordinates:
this gives the right norm exponent and the right minimum for content.
The passage from actual relative norms to these rows, and the analytic
mass estimate, are separate paper arguments.
-/

public section
namespace Yamamura.Research.OrientationParity

structure Depths where
  a₀ : ℕ
  a₁ : ℕ
  b₀ : ℕ
  b₁ : ℕ

namespace Depths

def lower (x : Depths) : ℕ := (x.a₀ + x.a₁) % 2
def upper (x : Depths) : ℕ := (x.b₀ + x.b₁) % 2
def direct (x : Depths) : ℕ := min (x.a₀ + x.b₀) (x.a₁ + x.b₁) % 2
def switched (x : Depths) : ℕ := min (x.a₀ + x.b₁) (x.a₁ + x.b₀) % 2

def internalOnly (x : Depths) : ℕ :=
  if lower x = 0 ∧ x.a₀ % 2 ≠ x.b₀ % 2 then 1 else 0
def opposite (x : Depths) : ℕ :=
  if lower x = 1 ∧ x.a₀ % 2 ≠ x.b₀ % 2 then 1 else 0
def same (x : Depths) : ℕ :=
  if lower x = 1 ∧ x.a₀ % 2 = x.b₀ % 2 then 1 else 0

/-- The four identities are identities of ordinary natural-number
exponents, not just congruences. At most one of I, U, V is active. -/
theorem table (x : Depths) (h : lower x = upper x) :
    lower x = opposite x + same x ∧
    upper x = opposite x + same x ∧
    direct x = internalOnly x + opposite x ∧
    switched x = internalOnly x + same x ∧
    internalOnly x + opposite x + same x ≤ 1 := by
  unfold internalOnly opposite same direct switched
  unfold lower upper at *
  split_ifs <;> omega

end Depths

/-- Squarefree support product for a given local exponent function. -/
def supportProduct (s : Finset ℕ) (x : ℕ → Depths) (f : Depths → ℕ) : ℕ :=
  ∏ p ∈ s, p ^ f (x p)

private theorem support_mul {s : Finset ℕ} {x : ℕ → Depths} {f g h : Depths → ℕ}
    (he : ∀ p ∈ s, f (x p) = g (x p) + h (x p)) :
    supportProduct s x f = supportProduct s x g * supportProduct s x h := by
  unfold supportProduct
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  rw [he p hp, pow_add]

open Depths

/-- Simultaneous squarefree support identities R'=S'=UV, c₀=IU and
c₁=IV for arbitrary finite valuation data with equal row parities. -/
theorem orientation_products {s : Finset ℕ} {x : ℕ → Depths}
    (hs : ∀ p ∈ s, lower (x p) = upper (x p)) :
    supportProduct s x lower = supportProduct s x opposite * supportProduct s x same ∧
    supportProduct s x upper = supportProduct s x opposite * supportProduct s x same ∧
    supportProduct s x direct = supportProduct s x internalOnly * supportProduct s x opposite ∧
    supportProduct s x switched = supportProduct s x internalOnly * supportProduct s x same := by
  exact ⟨support_mul fun p hp => (table _ (hs p hp)).1,
    support_mul fun p hp => (table _ (hs p hp)).2.1,
    support_mul fun p hp => (table _ (hs p hp)).2.2.1,
    support_mul fun p hp => (table _ (hs p hp)).2.2.2.1⟩

end Yamamura.Research.OrientationParity
