import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

namespace Yamamura.Research.TwoProbeRelativePositions

/-- A probe bit at the opposite label adds its rational norm bit.
The opposite-label sum is exactly the discrepancy between the layers. -/
theorem aligned_discrepancy (p₀ p₁ norm₁ lower upper : ZMod 2)
    (hl : lower=p₀+p₁) (hu : upper=p₀+p₁+norm₁) :
    lower+upper=norm₁ := by decide +revert

/-- The two rational characters distinguish all odd residues mod eight.
Bits one are negative. Columns are (2/x), (-1/x). -/
def code (k : ℕ) : Bool × Bool :=
  (k%8 == 3 || k%8 == 5, k%4 == 3)

theorem residue_code :
    [1,3,5,7].map code = [(false,false),(true,true),(true,false),(false,true)] := by
  decide

theorem no_empty_position (a b : ZMod 8) (ha : a*a=1)
    (h : a*b=1) : b=a := by decide +revert

/-- Distinct prime-power costs in the same congruence class. -/
theorem class3 (a b : ℕ) (h₁ : 1≤a) (h₂ : a<b)
    (ha : a%4=1) (hb : b%4=1) (h₃ : a%3≠1) :
    5≤a ∧ 9≤b := by omega

theorem class5 (a b : ℕ) (h₁ : 1≤a) (h₂ : a<b)
    (ha : a%4=2) (hb : b%4=2) :
    2≤a ∧ 6≤b := by omega

theorem class7 (a b : ℕ) (h₁ : 1≤a) (h₂ : a<b)
    (ha : a%4=3) (hb : b%4=3) (h₃ : b%3≠1) :
    3≤a ∧ 11≤b := by omega

theorem class1 (k : ℕ) (hk : 1≤k) (h₄ : k%4=0) (h₃ : k%3≠1) :
    8≤k := by omega

theorem three_costs_cover_all (n : ℕ) (h : 49≤n) :
    (10*n+1)*(18*n+1) < (4*n+1)^3 ∧
    (4*n+1)*(12*n+1) < (4*n+1)^3 ∧
    (6*n+1)*(22*n+1) < (4*n+1)^3 := by
  have hn : 0≤n*(n-49) := Nat.zero_le _
  have hnn : 49*n ≤ n*n := Nat.mul_le_mul_right n h
  have hnnn : 49*(n*n) ≤ n*n*n := by
    have h' := Nat.mul_le_mul_right n hnn
    nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

end Yamamura.Research.TwoProbeRelativePositions
