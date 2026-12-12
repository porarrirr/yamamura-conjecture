module

public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Tactic.Ring
public import Lean.Elab.Tactic.Omega

public section

namespace Yamamura.Research.StratifiedRamifiedSquareclass

/-- One Hensel step improves the product precision by a factor of p. -/
theorem hensel_product_step {R : Type*} [CommRing R]
    (A U V B C du dv q p t : R)
    (h₁ : A-U*V=q*B) (h₂ : B-(V*du+U*dv)=p*C) (h₃ : q=p*t) :
    A-(U+q*du)*(V+q*dv) = p*q*(C-t*du*dv) := by
  calc
    _ = (A-U*V)-q*(V*du+U*dv)-q*q*du*dv := by ring
    _ = q*(B-(V*du+U*dv))-q*q*du*dv := by rw [h₁]; ring
    _ = q*(p*C)-q*q*du*dv := by rw [h₂]
    _ = _ := by rw [h₃]; ring

/-- Mixed thresholds for the original center translate to the normalized
Hensel-stratum depths used by the computation. -/
theorem mixed_depth_index (e v s : ℕ) (h : e ≤ v) :
    2*s+1 ≤ v-e ↔ e+2*s+1 ≤ v := by omega

theorem odd_sector_partition (f g d : ℕ) (h : g+f=d) : d-g=f := by omega

theorem normalization_exponent_even (k t : ℕ) : k*(2*t)%2 = 0 := by
  rw [← Nat.mul_assoc, Nat.mul_comm k 2, Nat.mul_assoc]
  simp

end Yamamura.Research.StratifiedRamifiedSquareclass
