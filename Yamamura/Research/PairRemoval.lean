module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Internal pairs and relative displacements at a fixed prime square -/

public section
namespace Yamamura.Research.PairRemoval

/-- At each binary merge retain at most one of the two places, losing
twice the minimum and preserving the norm parity. -/
theorem strip_pair (x y : ℕ) :
    x + y = 2 * min x y + ((x-y) + (y-x)) ∧
    ((x-y) = 0 ∨ (y-x) = 0) ∧ ((x-y) + (y-x)) % 2 = (x+y) % 2 := by
  omega

/-- If two children have at most one occupied slot apiece, then the
ordered pair of occupied slots, when present, is unique. -/
theorem unique_pair {ι : Type*} (L R : ι → Prop)
    (hL : ∀ x y, L x → L y → x = y) (hR : ∀ x y, R x → R y → x = y)
    {x y x' y' : ι} (hx : L x) (hy : R y) (hx' : L x') (hy' : R y') :
    (x,y) = (x',y') := by
  rw [hL x x' hx hx', hR y y' hy hy']

/-- Subtract the common depth at the last (cross-layer) stage. -/
theorem common_depth (x y : ℕ) (h : (x+y) % 2 = 0) :
    min x y % 2 = x % 2 ∧ min x y % 2 = y % 2 ∧
    (x - min x y) % 2 = 0 ∧ (y - min x y) % 2 = 0 := by
  omega

/-- Two adjustable columns generate the entire residual congruence.
Here x,y denote their shift factors. -/
theorem two_columns {A : Type*} [CommRing A] (x y a b : A)
    (h : ∃ w, b - x * a = (y - x) * w) :
    ∃ u v : A, u + v = a ∧ x * u + y * v = b := by
  obtain ⟨w, hw⟩ := h
  refine ⟨a - w, w, by ring, ?_⟩
  calc
    x * (a - w) + y * w = x * a + (y - x) * w := by ring
    _ = b := by rw [← hw]; ring

/-- Two common prime powers, each 1+2kq², have the same k mod 4
when their product is 1 mod 8 and q is odd. -/
theorem same_mod_four (k l : ℕ) (n : ℕ) (hn : n % 8 = 1)
    (h : ((1 + 2*k*n) * (1 + 2*l*n)) % 8 = 1) : k % 4 = l % 4 := by
  rw [Nat.mul_mod, Nat.add_mod, Nat.mul_mod (2*k), hn, Nat.add_mod 1 (2*l*n),
    Nat.mul_mod (2*l)] at h
  rw [hn, mul_one, mul_one] at h
  have hk : (2*k) % 8 = 2*(k%4) := by omega
  have hl : (2*l) % 8 = 2*(l%4) := by omega
  rw [hk, hl] at h
  have ku : k % 4 < 4 := Nat.mod_lt _ (by decide)
  have lu : l % 4 < 4 := Nat.mod_lt _ (by decide)
  generalize k % 4 = a at *
  generalize l % 4 = b at *
  have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl <;> (revert h; decide)

/-- Exact small alternatives for the opposite directions. -/
theorem odd_options (k l : ℕ) (h : k < l) (ho : k % 2 = 1)
    (hs : k % 4 = l % 4) (hk : k % 3 ≠ 1) (hl : l % 3 ≠ 1) :
    (3 ≤ k ∧ 11 ≤ l) ∨ (5 ≤ k ∧ 9 ≤ l) := by
  omega

/-- Non-opposite directions in the quartic field exclude 2 and 8. -/
theorem even_options (k l : ℕ) (h : k < l) (hp : 0 < k) (ho : k % 2 = 0)
    (hs : k % 4 = l % 4) (hk : k % 3 ≠ 1) (hl : l % 3 ≠ 1)
    (hk2 : k ≠ 2) (hk8 : k ≠ 8) (hl8 : l ≠ 8) : 6 ≤ k ∧ 14 ≤ l := by
  omega

end Yamamura.Research.PairRemoval
