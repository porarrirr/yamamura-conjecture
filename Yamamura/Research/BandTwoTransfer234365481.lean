import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Primality.Lucas

namespace Yamamura.Research.BandTwoTransfer234365481

open Mathlib.Tactic.Primality
open Polynomial
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

private theorem lucas2 : powMod 2 51709266 103418533 = 103418532 := by norm_num [powMod]
private theorem lucas3 : powMod 2 34472844 103418533 = 91092116 := by norm_num [powMod]
private theorem lucas7 : powMod 2 14774076 103418533 = 89600427 := by norm_num [powMod]
private theorem lucas45599 : powMod 2 2268 103418533 = 90913638 := by norm_num [powMod]

/-- Exact primality certificate for the previously known above-degree prime. -/
theorem p_prime : Nat.Prime 103418533 := by
  apply prime_of_lucasCheck (a := 2)
    (factorization := [(2,2),(3,4),(7,1),(45599,1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> norm_num
  · simp [lucasCheck, List.all,
      show ((103418533 : ℕ)-1)/2 = 51709266 by decide,
      show ((103418533 : ℕ)-1)/3 = 34472844 by decide,
      show ((103418533 : ℕ)-1)/7 = 14774076 by decide,
      show ((103418533 : ℕ)-1)/45599 = 2268 by decide,
      lucas2,lucas3,lucas7,lucas45599]

theorem band_arithmetic :
    (234365481 : ℕ) = 15309^2 ∧
    6*2^27 ≤ 4*234365481 ∧ 4*234365481 < 7*2^27 ∧
    2*103418533 ≤ 234365481 ∧ 234365481 < 3*103418533 := by decide

theorem base_power_check :
    powMod 103418531 234365481 103418533 = 85193674 := by norm_num [powMod]

theorem euler_power_check :
    powMod 75020642 51709266 103418533 = 103418532 := by norm_num [powMod]

theorem base_power :
    (-2 : ZMod 103418533)^234365481 = 85193674 := by
  have h : (-2 : ZMod 103418533) = (103418531 : ℕ) := by decide
  rw [h, ← Nat.cast_pow, ← ZMod.natCast_mod, ← powMod_def, base_power_check]
  rfl

theorem residue_matches :
    (-3 : ZMod 103418533) * 75020642 =
      (-2 : ZMod 103418533)^234365481 - 1 := by
  rw [base_power]
  decide

theorem residue_not_square : ¬ IsSquare (75020642 : ZMod 103418533) := by
  let : Fact (Nat.Prime 103418533) := ⟨p_prime⟩
  have h0 : (75020642 : ZMod 103418533) ≠ 0 := by decide
  have he : (75020642 : ZMod 103418533) ^ (103418533 / 2) = -1 := by
    change ((75020642 : ℕ) : ZMod 103418533)^51709266 = -1
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, ← powMod_def, euler_power_check]
    decide
  intro hs
  have hl : legendreSym 103418533 75020642 = 1 :=
    (legendreSym.eq_one_iff 103418533 h0).mpr hs
  have hx := legendreSym.eq_pow 103418533 75020642
  rw [hl] at hx
  have hn : (1 : ZMod 103418533) ≠ -1 := by decide
  exact hn (hx.trans he)

/-- The generic resultant identity used for the band-two reduction,
    after Frobenius has identified the reduction as C(c)*(X*(X-t))^k. -/
theorem band_two_resultant {K : Type*} [Field K]
    (g : K[X]) (c t : K) (m k : ℕ) (hm : g.natDegree ≤ m) :
    g.resultant (Polynomial.C c *
      ((Polynomial.X : K[X]) * (Polynomial.X - Polynomial.C t))^k) m (2*k) =
      c^m * (g.coeff 0 * g.eval t)^k := by
  rw [mul_pow, resultant_C_mul_right]
  have h := resultant_mul_right g ((Polynomial.X : K[X])^k)
    ((Polynomial.X - Polynomial.C t)^k) m hm
  have hd0 : ((Polynomial.X : K[X])^k).natDegree = k := by simp
  have hdt : ((Polynomial.X - Polynomial.C t)^k).natDegree = k := by
    simp
  rw [hd0, hdt, resultant_X_pow_right g m k hm,
    resultant_X_sub_C_pow_right g t m k hm] at h
  rw [show 2*k=k+k by omega, h]
  have hs : (-1 : K)^(m*k) * (-1)^(m*k) = 1 := by rw [← mul_pow]; simp
  calc
    _ = c^m * ((-1)^(m*k) * (-1)^(m*k) * (g.coeff 0)^k * (g.eval t)^k) := by ring
    _ = _ := by rw [hs, one_mul, mul_pow]

end Yamamura.Research.BandTwoTransfer234365481
