module

public import Yamamura.Research.TranslatedTorsionCut
public import Mathlib.Tactic.Primality.Lucas
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace Yamamura.Research.TranslatedTorsionCut.Anchor

open Mathlib.Tactic.Primality

def p : ℕ := 919
def n : ℕ := 459
def q : ℕ := p*p

set_option maxRecDepth 30000
set_option maxHeartbeats 9000000

theorem probe_prime : p.Prime := by norm_num [p]

/-- The two torsion residues are in one proper cross edge, but lie in
distinct conductor sectors. The smaller order divides the larger. -/
theorem proper_cross_edge :
    n+n+1=p ∧ (458*612)%p=1 ∧ (462+458)%p=1 ∧ (462*612)%p≠1 ∧
    powMod 462 n p=1 ∧ powMod 462 153 p≠1 ∧ powMod 462 27 p≠1 ∧
    powMod 612 153 p=1 ∧ powMod 612 51 p≠1 ∧ powMod 612 9 p≠1 := by
  decide +kernel

theorem lifts :
    powMod 462 p q=844104 ∧ powMod 612 p q=759706 ∧
    powMod 844104 n q=1 ∧ powMod 759706 n q=1 := by
  decide +kernel

/-- Fermat–Euler inverse arithmetic modulo p², followed by Horner-style
successive powers. This computes the normalized values, not all factors. -/
def harmonic (z : ℕ) : ℕ :=
  ((List.range n).foldl (fun w j ↦
      let u := w.1*z % q
      (u, (w.2+u*powMod (j+1) (p*(p-1)-1) q) % q)) (1,1)).2

theorem depth_one_lower : harmonic 759706 = p*413 := by decide +kernel
theorem depth_one_upper : harmonic 844104 = p*535 := by decide +kernel

end Yamamura.Research.TranslatedTorsionCut.Anchor
