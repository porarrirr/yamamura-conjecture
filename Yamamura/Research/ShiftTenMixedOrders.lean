module

public import Mathlib

@[expose] public section

/-! Fixed shift ten: finite difference core, kernel-checked finite-difference core.
    The bridge from the Mobius product to this finite table remains separate.
    No Lean execution was available in the submitting environment. -/

namespace Yamamura.Research.ShiftTenMixedOrders

def f (x : Fin 4) : Fin 2 :=
  if x = 1 ∨ x = 2 then 1 else 0

def delta (h : Fin 4) (g : Fin 4 → Fin 2) (x : Fin 4) : Fin 2 :=
  g (x + h) + g x

theorem second_difference (x h k : Fin 4) :
    delta h (delta k f) x =
      (if h.val % 2 = 1 ∧ k.val % 2 = 1 then 1 else 0) := by
  fin_cases x <;> fin_cases h <;> fin_cases k <;> decide

theorem third_difference (x h k l : Fin 4) :
    delta h (delta k (delta l f)) x = 0 := by
  unfold delta
  fin_cases x <;> fin_cases h <;> fin_cases k <;> fin_cases l <;> decide

end Yamamura.Research.ShiftTenMixedOrders
