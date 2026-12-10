module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Primality.Lucas
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace Yamamura.Research.FirstInteriorBandCut

/-- A nonzero constant column coordinate forces each selected square minor to vanish. -/
theorem minor_zero_of_nonzero_coordinate {F : Type*} [Field F] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (i : Fin n)
    (hi : v i ≠ 0) (h : M.mulVec v = 0) (rows : Fin n → Fin m) :
    (M.submatrix rows id).det = 0 := by
  by_contra hn
  have hu : IsUnit (M.submatrix rows id) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)
  have hz : (M.submatrix rows id).mulVec v = (M.submatrix rows id).mulVec 0 := by
    ext r
    have hh := congrFun h (rows r)
    simpa [Matrix.mulVec, Matrix.submatrix] using hh
  exact hi (congrFun (Matrix.mulVec_injective_iff_isUnit.mpr hu hz) i)

/-- The first lane has just one remaining interior remainder; the second has three. -/
theorem interior_lanes (t q r : ℕ) (hlo : t + 2 ≤ q + r)
    (hhi : r < q) :
    (2*q = t+3 → r+1=q) ∧
    (2*q = t+5 → r+1=q ∨ r+2=q ∨ r+3=q) := by
  constructor <;> omega

/-- Postponing these two quotient lanes raises the necessary digit threshold. -/
theorem necessary_digit (t q r : ℕ) (ht : 1 ≤ t) (hodd : t % 2 = 1)
    (hlo : t+2 ≤ q+r) (hhi : r<q)
    (hfirst : 2*q ≠ t+3) (hsecond : 2*q ≠ t+5) :
    t*t + 8*t ≤ 2*(t*q+r)+3 := by
  have hq : t+7 ≤ 2*q := by omega
  have hmul := Nat.mul_le_mul_right (t-1) hq
  have ht' : t-1+1=t := by omega
  have hlin := hlo
  zify at hmul ht' hlin ⊢
  nlinarith only [hmul, ht', hlin]

/-- For odd relative lengths at least nine, the high-quotient sector is already beyond it. -/
theorem high_digit (t q r : ℕ) (ht : 9 ≤ t) (hq : t ≤ q) :
    t*t + 8*t ≤ 2*(t*q+r)+3 := by
  have hprod := Nat.mul_le_mul_left t hq
  have hpos := Nat.zero_le r
  have hc := Nat.mul_le_mul_right t ht
  nlinarith only [hprod, hpos, hc]

open Mathlib.Tactic.Primality

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def controls : List (ℕ × ℕ) :=
  [(8319,118983887), (8445,119881523), (8446,119888635), (8447,119895747)]

theorem control_primes : (127:ℕ).Prime ∧ (11939:ℕ).Prime := by norm_num

theorem relative_order_data :
    11939%127=1 ∧ 11939%(127^2)≠1 ∧ powMod 11939 127 (127^2)=1 := by
  decide +kernel

/-- The four symbolic shapes occur in actual strict-Q3 degrees at relative length 127. -/
theorem control_geometry :
    (controls.all fun (b,s) ↦
      let n := s*s
      decide (s%2=1 ∧ s%127=0 ∧ s%(127^2)≠0 ∧ b<11939 ∧
        6*2^53≤4*n ∧ 4*n<7*2^53 ∧ b*11939^3≤n ∧ n<(b+1)*11939^3)) = true := by
  decide +kernel

end Yamamura.Research.FirstInteriorBandCut
