module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.P29OrbitParity

/-- An orbit of even degree contributes an even valuation; an odd
degree orbit contributes the parity of its root valuation. -/
public theorem weightedOrbitParity (d v : ℕ) :
    (d * v) % 2 = (if d % 2 = 0 then 0 else v % 2) := by
  rw [Nat.mul_mod]
  have hd : d % 2 = 0 ∨ d % 2 = 1 := by omega
  rcases hd with hd | hd <;> simp [hd]

/-- Explicit modular powers for the finite digit certificates. -/
def powMod (a m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | k+1 => (a * powMod a m k) % m

def harmonic (n a m phi : ℕ) : ℕ :=
  ((List.range n).foldl (fun (st : ℕ × ℕ) k =>
    let i := k+1
    let z := (st.2 * a) % m
    if i % 29 = 0 then (st.1,z)
    else ((st.1 + z * powMod i m (phi-1)) % m,z)) (0,1)).1

public def secondDigit (m a r c : ℕ) : ℕ :=
  (harmonic m a 841 812 / 29 + c + harmonic (29*m+r) (a%29) 29 28) % 29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
public theorem example_secondDigit_zero : secondDigit 8 574 20 0 = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
public theorem example_secondDigit_nonzero : secondDigit 8 574 19 0 ≠ 0 := by decide

end Yamamura.Research.P29OrbitParity
