import Mathlib

/-! Finite arithmetic candidate for the p=71 third-band two-root depth
certificate. The harmonic-prefix and norm bridges remain prose obligations.
This file has not been compiled. -/

namespace Yamamura.Research.P71TwoRootDepth

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def modPow (a : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => (modPow a k * a) % 71

def harmonic (r t : Nat) : Nat :=
  (List.range t).foldl
    (fun s j => (s + modPow r (j + 1) * modPow (j + 1) 69) % 71) 0

def residue5 (t : Nat) : Nat := (59 + 54 * harmonic 5 t) % 71

def residue29 (t : Nat) : Nat := (25 + 36 * harmonic 29 t) % 71

def depthTwo29 (u : Nat) : Nat := (24 + 18 * harmonic 29 u) % 71

theorem rootOrders_arithmetic :
    modPow 5 5 = 1 ∧ modPow 29 35 = 1 ∧
    modPow 29 5 ≠ 1 ∧ modPow 29 7 ≠ 1 := by decide

theorem digit5 :
    (List.range 71).filter (fun t => residue5 t == 0) = [] := by decide

theorem digit29 :
    (List.range 71).filter (fun t => residue29 t == 0) = [38] := by decide

theorem thirdDigit29 :
    (List.range 71).filter (fun u => depthTwo29 u == 0) = [64] := by decide

theorem oddTotal : (1 + 2 : Nat) % 2 = 1 := by decide

end Yamamura.Research.P71TwoRootDepth
