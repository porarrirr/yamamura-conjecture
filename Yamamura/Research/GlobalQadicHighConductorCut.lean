module

public import Mathlib

/-! Elementary arithmetic candidate for the high-conductor lifting-depth cut.
The cyclotomic support, LTE, and global norm bridges are not formalized here. -/

namespace Yamamura.Research.GlobalQadicHighConductorCut

public theorem cutoff_depth {j v t l C : ℕ}
    (hj : j ≤ v + t + l) (hC : l + t ≤ C) :
    j - C ≤ v := by
  omega

public theorem square_degree_defect {s J B : ℕ}
    (hs : 0 < s) (hB : 0 < B)
    (h : J * (J + 1) * B ≤ s * s) : J < s := by
  by_contra! h'
  have h1 : s * s < s * (s + 1) := by
    nlinarith
  have h2 : s * (s + 1) ≤ J * (J + 1) :=
    Nat.mul_le_mul h' (by omega)
  have h3 : J * (J + 1) ≤ J * (J + 1) * B := by
    simpa only [Nat.mul_one] using
      (Nat.mul_le_mul_left (J * (J + 1)) (show 1 ≤ B by omega))
  omega


/-- Exact hard fourth-power dimensions of the full row control. -/
public theorem hard_control_dimensions :
    101 ^ 4 = 104060401 ∧
    10201 ^ 2 = 104060401 ∧
    3 * 2 ^ 25 ≤ 104060401 ∧ 104060401 < 7 * 2 ^ 24 := by
  exact ⟨rfl, rfl, by decide, by decide⟩

/-- Exact replay dimensions. -/
public theorem replay_dimensions :
    2 + 111 + 3 = 116 := by
  rfl

end Yamamura.Research.GlobalQadicHighConductorCut
