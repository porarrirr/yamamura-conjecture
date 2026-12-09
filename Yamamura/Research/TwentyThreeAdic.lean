module

public import Mathlib

@[expose] public section

/-! Kernel-checked finite arithmetic certificates for the band-19 odd orbit.
The p-adic connection is not yet formalized. -/

namespace Yamamura.Research.TwentyThreeAdic

/-- Modular exponentiation by repeated modular multiplication. -/
def powMod (a q k : ℕ) : ℕ :=
  (List.range k).foldl (fun v _ => (v * a) % q) 1

/-- Inverse candidate modulo 23 or 23² for units, using Euler's theorem. -/
def invMod (a q phi : ℕ) : ℕ := powMod a q (phi - 1)

/-- At the Teichmüller lift of 4 in leading band 19, the first two digits
of the normalized root evaluation (for e ≥ 2). -/
def secondDigit19 (r : ℕ) : ℕ :=
  let t := powMod 4 529 23
  let first := (List.range 19).foldl
    (fun v j => (v + invMod (j+1) 529 506 * powMod t 529 (j+1)) % 529) 0
  let second := (List.range (19*23+r)).foldl
    (fun v j =>
      if (j+1) % 23 = 0 then v
      else (v + invMod (j+1) 23 22 * powMod 4 23 (j+1)) % 23) 0
  (first + 23 * second) % 529 / 23

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem band19_table :
    (List.range 23).map secondDigit19 =
      [9,22,2,10,11,5,8,15,5,18,5,10,13,17,22,10,11,8,12,9,16,12,3] := by
  decide

theorem band19_table_nonzero :
    ((List.range 23).map secondDigit19).all (fun x => x != 0) = true := by
  rw [band19_table]
  decide

end Yamamura.Research.TwentyThreeAdic
