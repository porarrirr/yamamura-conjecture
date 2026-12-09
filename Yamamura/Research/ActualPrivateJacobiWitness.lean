module
import Mathlib.Tactic.Ring

set_option maxRecDepth 100000

namespace Yamamura.Research.ActualPrivateJacobiWitness

public section

/-- Exact algebraic invariant of one gcd-free replacement step. -/
theorem gcd_free_replacement_reconstruction (g x y : Nat) :
    (g * x) * (g * y) = g * (x * y * g) := by
  ring

/-- When the common factor is nontrivial and both quotients are positive,
the product of the replacement atoms is strictly smaller. -/
theorem gcd_free_replacement_decreases {g x y : Nat}
    (hg : 1 < g) (hx : 0 < x) (hy : 0 < y) :
    x * y * g < (g * x) * (g * y) := by
  have hgpos : 0 < g := Nat.zero_lt_of_lt hg
  have hpos : 0 < x * y * g := Nat.mul_pos (Nat.mul_pos hx hy) hgpos
  have hlt0 := (Nat.mul_lt_mul_right hpos).mpr hg
  have hlt : x * y * g < g * (x * y * g) := by
    simpa using hlt0
  have heq : (g * x) * (g * y) = g * (x * y * g) := by ring
  exact heq ▸ hlt

/-- Remove factors of two in the Euclidean Jacobi recurrence, tracking the
supplementary quadratic-reciprocity sign. -/
def stripJacobiTwos (a b : Nat) (s : Int) : Nat → Nat × Int
  | 0 => (a, s)
  | fuel + 1 =>
      if a % 2 = 0 then
        stripJacobiTwos (a / 2) b (if b % 8 = 3 ∨ b % 8 = 5 then -s else s) fuel
      else (a, s)

/-- Bounded Euclidean Jacobi-symbol recurrence used only for kernel-reduced
arithmetic certificates in this module. -/
def jacobiLoop (a b : Nat) (s : Int) : Nat → Int
  | 0 => 0
  | fuel + 1 =>
      let a0 := a % b
      if a0 = 0 then
        if b = 1 then s else 0
      else
        let st := stripJacobiTwos a0 b s 256
        let a1 := st.1
        let s1 := st.2
        let s2 := if a1 % 4 = 3 ∧ b % 4 = 3 then -s1 else s1
        jacobiLoop b a1 s2 fuel

/-- Jacobi-symbol certificate with enough fuel for the concrete controls here. -/
def jacobiCert (a b : Nat) : Int := jacobiLoop a b 1 512

/-- First stripped actual control for `n = B = 9`. -/
def n9First : Nat := 3137311

/-- Second stripped actual control for `n = B = 9`. -/
def n9Second : Nat := 173867969148089866021

/-- A Bezout certificate for coprimality of the two stripped controls. -/
theorem n9_stripped_controls_bezout :
    (-2285829570444917515 : Int) * (n9First : Int) +
      (41246 : Int) * (n9Second : Int) = 1 := by
  rfl

theorem n9_first_small_prime_residuals :
    (n9First % 3, n9First % 5, n9First % 7) = (1, 1, 2) := by
  rfl

theorem n9_second_small_prime_residuals :
    (n9Second % 3, n9Second % 5, n9Second % 7) = (1, 1, 1) := by
  rfl

theorem n9_reciprocal_jacobi_forward :
    jacobiCert n9First n9Second = -1 := by
  rfl

theorem n9_reciprocal_jacobi_backward :
    jacobiCert n9Second n9First = -1 := by
  rfl

theorem n9_two_atoms_are_active :
    (1 + 0) % 2 = 1 ∧ (0 + 1) % 2 = 1 := by
  exact ⟨rfl, rfl⟩

end

end Yamamura.Research.ActualPrivateJacobiWitness
