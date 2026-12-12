import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Basic

namespace Yamamura.Research.TameCoreRamifiedPushdown
open scoped BigOperators

/-- Finite ramified correction after the Hasse and unit terms are combined. -/
theorem combine {I : Type*} [Fintype I]
    (depth old pushed : I → ZMod 2) (identityUnit identityRatio : ZMod 2) :
    (identityUnit + ∑ i, depth i * (pushed i + old i)) +
      (identityRatio + ∑ i, depth i * old i) =
    identityRatio + identityUnit + ∑ i, depth i * pushed i := by
  have h : (∑ i, depth i * (pushed i + old i)) =
      (∑ i, depth i * pushed i) + ∑ i, depth i * old i := by
    simp_rw [mul_add]
    exact Finset.sum_add_distrib
  rw [h]
  have hz : (2 : ZMod 2) = 0 := by decide
  calc
    _ = identityRatio + identityUnit + (∑ i, depth i * pushed i) +
         2 * (∑ i, depth i * old i) := by ring
    _ = _ := by rw [hz, zero_mul, add_zero]

/-- When the full local valuation is even, the identity unit term can be
distributed over the positive-degree shadow orbits. -/
theorem distributeIdentity {I : Type*} [Fintype I]
    (depth residueDegree pushed : I → ZMod 2)
    (identityDepth a : ZMod 2)
    (h : identityDepth = ∑ i, depth i * residueDegree i) :
    identityDepth * a + (∑ i, depth i * pushed i) =
      ∑ i, depth i * (pushed i + residueDegree i * a) := by
  rw [h, Finset.sum_mul, add_comm]
  simp_rw [mul_add, Finset.sum_add_distrib, mul_assoc]

theorem oddDifferentTerm (p j : ℕ) (hp : p % 2 = 1) (hj : 1 ≤ j)
    (ht : 3 ≤ p) :
    (p^(j-1) * (j*(p-1)-1)) % 2 = 1 := by
  have h₁ : (p-1) % 2 = 0 := by omega
  have h₂ : (j*(p-1)) % 2 = 0 := by rw [Nat.mul_mod, h₁]; simp
  have h₃ : 1 ≤ j*(p-1) := Nat.mul_pos (by omega) (by omega)
  have h₄ : (j*(p-1)-1) % 2 = 1 := by omega
  rw [Nat.mul_mod, Nat.pow_mod, hp, one_pow, h₄]
  decide

/-- The parity coupling the pure cyclotomic binary blocks after grouping
the square half-rank into hyperbolic planes. -/
theorem pureHasseRatioParity (h k l jOdd pairsU pairsV : ZMod 2)
    (hh : h = 0) (hodd : jOdd = pairsU + pairsV + k*l)
    (hsplit : k+l = 0) :
    jOdd + pairsU + pairsV + k*(h-k) + l*(h-l) = k*l := by
  have hl : l = -k := by
    calc l = (k+l)-k := by ring
         _ = -k := by rw [hsplit, zero_sub]
  have hz : (2 : ZMod 2) = 0 := by decide
  rw [hh, hodd, hl]
  calc
    _ = k * -k + 2 * (pairsU + pairsV - k^2) := by ring
    _ = _ := by rw [hz, zero_mul, add_zero]

theorem fractionalDepthBetween (L e h b : ℕ)
    (hpos : 0 < h*b) (hsmall : h*b < e) :
    L*e < L*e+h*b ∧ L*e+h*b < (L+1)*e := by
  rw [Nat.add_mul, one_mul]
  omega

theorem fractionalDepthParity (L e h b : ℕ)
    (he : e%2=0) (hb : b%2=1) : (e*L+h*b)%2=h%2 := by
  rw [Nat.add_mod, Nat.mul_mod e L, Nat.mul_mod h b, he, hb]
  simp

def mpow (m a k : ℕ) : ℕ :=
  ((List.range 20).foldl (fun (r, b, e) _ =>
    ((if e % 2 = 1 then r*b else r) % m, b*b % m, e/2))
    (1, a, k)).1

def harmonicExpansion (p y h : ℕ) : ℕ :=
  ((List.range (p-1)).foldl (fun r i =>
    let b := i+1
    (r + mpow p y b * b.choose h * mpow p (b*b) (p-2)) % p) 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem splitThirdOrder59 :
    mpow 59 48 29 = 1 ∧ 48 ≠ 1 ∧
    harmonicExpansion 59 48 1 = 0 ∧
    harmonicExpansion 59 48 2 = 0 ∧
    harmonicExpansion 59 48 3 ≠ 0 := by decide

theorem localSquareUnequalSigns30081 :
    32 * 26 * 2 % 37 = 36 ∧ mpow 37 36 18 = 1 ∧
    mpow 37 ((37-26)*2) 18 = 36 ∧
    mpow 37 ((38-34)*(38-33)) 18 = 36 ∧
    mpow 37 (38-mpow 37 34 3) 18 = 1 ∧
    mpow 37 (38-mpow 37 33 3) 18 = 1 ∧
    mpow 7 5 3 = 6 := by decide

theorem localSquareEqualSigns3591 :
    8 * 18 * 4 % 19 = 6 ∧ mpow 19 6 9 = 1 ∧
    mpow 19 ((19-18)*4) 9 = 1 ∧
    mpow 19 ((20-17)*(20-7)) 9 = 1 ∧
    mpow 19 ((20-mpow 19 17 4)*(20-mpow 19 7 4)) 9 = 18 := by decide

end Yamamura.Research.TameCoreRamifiedPushdown
