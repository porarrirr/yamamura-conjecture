module

public import Mathlib.Tactic.Primality.Lucas
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Yamamura.Research.ShortGapAngularTrace

/-- Signed compression of a reciprocal pair from its even and odd coordinates. -/
theorem reciprocal_product {F : Type*} [CommRing F] (u v y a e d : F)
    (hs : u+v=e) (hd : u-v=d*a) (ht : d^2=y^2-4) :
    4*(u*v) = e^2-(y^2-4)*a^2 := by
  calc
    4*(u*v) = (u+v)^2-(u-v)^2 := by ring
    _ = e^2-(d*a)^2 := by rw [hs,hd]
    _ = e^2-d^2*a^2 := by ring
    _ = e^2-(y^2-4)*a^2 := by rw [ht]

theorem trace_square_difference {F : Type*} [Field F] (x : F) (hx : x ≠ 0) :
    (x-x⁻¹)^2 = (x+x⁻¹)^2-4 := by
  calc
    (x-x⁻¹)^2 = (x+x⁻¹)^2-4*(x*x⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hx, mul_one]

/-- A nonzero symmetric term excludes a common reciprocal stationary root. -/
theorem no_double_root {F : Type*} [Field F] (u v e : F)
    (hs : u+v=e) (h : e ≠ 0) (hu : u=0) : v ≠ 0 := by
  intro hv
  apply h
  simpa [hu,hv] using hs.symm

/-- The helper-prime reduction cannot have an odd torsion zero. -/
theorem odd_torsion_no_neg_one {F : Type*} [Field F] (x : F) (d m : ℕ)
    (hd : d%2=1) (h2 : (2:F) ≠ 0) (hx : x^d=1) : x^m ≠ -1 := by
  intro h
  have H : ((-1:F)^d) = 1 := by rw [← h, ← pow_mul, Nat.mul_comm, pow_mul, hx, one_pow]
  have hOdd : Odd d := by
    exact ⟨d/2, by omega⟩
  rw [hOdd.neg_one_pow] at H
  apply h2
  calc
    (2:F) = 1+1 := by ring
    _ = -1+1 := by nth_rw 1 [← H]
    _ = 0 := neg_add_cancel 1

open Mathlib.Tactic.Primality

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def examples : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(5,29,22,14,37,13), (7,53,15,11,61,33), (21,443,286,27,449,380),
    (79,6247,6139,2810,6257,3333), (81,6563,1570,1183,6569,4444)]

theorem exact_unit_certificates :
    (examples.all fun (s,p,w,r,q,v) ↦
      decide (s*s<p ∧ s*s<q ∧ w≠0 ∧ w<p ∧ powMod r 2 p=w ∧
        0<v ∧ v<q ∧ powMod v ((q-1)/2) q=q-1)) = true := by
  decide +kernel

theorem probe_primality :
    (29:ℕ).Prime ∧ (37:ℕ).Prime ∧ (53:ℕ).Prime ∧ (61:ℕ).Prime ∧
    (443:ℕ).Prime ∧ (449:ℕ).Prime ∧ (6247:ℕ).Prime ∧ (6257:ℕ).Prime ∧
    (6563:ℕ).Prime ∧ (6569:ℕ).Prime := by norm_num

def sixFirst : List (ℕ × ℕ × ℕ) :=
  [(1693,924,262),(1697,1312,90),(1699,449,791),(1709,802,77),(1721,248,362),(1723,451,857)]

theorem six_first_units :
    (sixFirst.all fun (p,w,r) ↦ decide (0<w ∧ w<p ∧ powMod r 2 p=w)) = true ∧
      powMod 636 866 1733=1732 := by decide +kernel

theorem q3_geometry :
    (([(5,4),(7,5),(21,8),(41,10),(79,12),(81,12)] : List (ℕ × ℕ)).all
      fun (s,k) ↦ decide (s%2=1 ∧ 6*2^k≤4*s^2 ∧ 4*s^2<7*2^k)) = true := by
  decide +kernel

theorem first_seven_above_1681 :
    (List.range' 1682 52).filter (fun p ↦ decide p.Prime) =
      [1693,1697,1699,1709,1721,1723,1733] := by decide +kernel

/-- The two singular residues at the gap-six example have depth one. -/
def finiteLift (x : ℕ) : ℕ :=
  ((List.range 25).foldl (fun s j ↦
    (s+powMod x (j+1) 961*powMod (j+1) 929 961)%961) 1)

theorem singular_lifts :
    powMod 2 31 961=374 ∧ powMod 4 31 961=531 ∧
    powMod 374 25 961=1 ∧ powMod 531 25 961=1 ∧
    finiteLift 374=31*10 ∧ finiteLift 531=31*6 ∧
    (10*6)%31=29 ∧ powMod 29 15 31=30 := by decide +kernel

end Yamamura.Research.ShortGapAngularTrace
