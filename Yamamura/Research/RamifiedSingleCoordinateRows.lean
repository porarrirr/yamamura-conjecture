import Mathlib

/-! Finite arithmetic candidate for the two-digit ramified valuation rows.
The cyclotomic ideal-norm bridge is a separate paper proof.
It is now locally compiled; the bridge remains unformalized. -/

namespace Yamamura.Research.RamifiedSingleCoordinateRows

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def invMod (q j : Nat) : Nat :=
  ((List.range q).find? (fun k => (j * k) % q == 1)).getD 0

def harmonic (q k y : Nat) : Nat :=
  (List.range k).foldl
    (fun acc i => (acc + invMod q (i+1) * y^(i+1)) % q) 0

def geom (p m y : Nat) : Nat :=
  (List.range m).foldl (fun acc i => (acc + y^i) % p) 0

def base (p m y : Nat) : Nat :=
  let t := y^p % (p*p)
  (harmonic (p*p) m t / p + harmonic p (p-1) y * geom p m y) % p

def exceptional (p m y : Nat) : List Nat :=
  let h := base p m y
  (List.range p).filter
    (fun b => (h + y^m * harmonic p b y) % p == 0)

theorem lift47 : 12^47 % (47*47) = 623 := by decide
theorem lift67 : 14^67 % (67*67) = 2493 := by decide
theorem lift73 : 4^73 % (73*73) = 734 := by decide

theorem base47 : base 47 5 12 = 33 := by decide
theorem base67 : base 67 4 14 = 20 := by decide
theorem base73 : base 73 4 4 = 37 := by decide

theorem exceptions47 : exceptional 47 5 12 = [18,23,27] := by decide
theorem exceptions67 : exceptional 67 4 14 = [17,36] := by decide
theorem exceptions73 : exceptional 73 4 4 = [] := by decide

-- Elementary order and quadratic discriminant checks; interpreting these
-- in the finite field and the ramified norm formula remains separate.
theorem order_checks :
    12^23 % 47 = 1 ∧ 12 % 47 ≠ 1 ∧
    14^11 % 67 = 1 ∧ 14 % 67 ≠ 1 ∧
    4^9 % 73 = 1 ∧ 4^3 % 73 ≠ 1 ∧
    46^9 % 73 ≠ 1 ∧
    609^23 % 47 = 46 ∧ 165^33 % 67 = 66 := by decide


/-- Exact hard-degree dimensions of the largest explicit 47-adic control. -/
theorem hard_degree_dimensions :
    10923505 ^ 2 = 119322961485025 ∧
    3 * 2 ^ 45 ≤ 119322961485025 ∧
    119322961485025 < 7 * 2 ^ 44 := by
  exact ⟨rfl, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    187 + 9 + 3 + 2 = 201 := by
  rfl

end Yamamura.Research.RamifiedSingleCoordinateRows
