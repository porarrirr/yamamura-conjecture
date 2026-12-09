module

public import Yamamura.Research.RamifiedFiberTransfer
import all Yamamura.Research.RamifiedFiberTransfer
public import Yamamura.Research.DiscriminantObstructions
import all Yamamura.Research.DiscriminantObstructions
import all Yamamura.Research.PAdicBandReduction
import Mathlib.Tactic

public noncomputable section

namespace Yamamura.Research.RamifiedActualFiberDiscr

open Polynomial Finset
open scoped NNReal Classical
open PAdicBandReduction RamifiedFiberTransfer

variable {p : ℕ} [Fact p.Prime]
local notation "E" => PadicAlgCl p
local notation "v" => (Valued.v : Valuation E ℝ≥0)
local notation "P" => ((p : ℕ) : E)

theorem sourceResultant_eq_actual_critical (n : ℕ) (hn : 0<n) :
    sourceResultant n n=intCriticalProduct n := by
  have hF : (clearedTruncatedLog n).natDegree=n := by
    rw [← Polynomial.natDegree_map_eq_of_injective
      (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective),
      clearedTruncatedLog_map_rat,natDegree_C_mul,truncatedLog_natDegree hn]
    exact_mod_cast (PAdicBandReduction.lcmRange_pos n).ne'
  unfold sourceResultant intCriticalProduct
  change (geomSum (R:=ℤ) n).resultant (scaledTruncatedLog n) (n-1)
    (clearedTruncatedLog n).natDegree = _
  rw [hF,resultant_comm]
  have hE : Even ((n-1)*n) := by
    by_cases h : n%2=0
    · exact (show Even n from ⟨n/2,by omega⟩).mul_left _
    · exact (show Even (n-1) from ⟨(n-1)/2,by omega⟩).mul_right _
  rw [hE.neg_one_pow,one_mul]

/-- For an actual odd-square degree, a nonsquare tame resultant of
the degree-n polynomial implies the actual rational discriminant
is nonsquare. The only local comparison hypothesis is the
explicit shallow inequality at all tame roots. -/
theorem discr_nonsquare_of_tame_fiber (s m a e t : ℕ) (hm : 0<m)
    (hp3 : 3≤p) (hmp : ¬p∣m) (ha : 0<a)
    (hs : s%2=1) (hn : s^2=m*p^a) (hlo : p^e≤s^2) (hat : a+t≤e+1)
    (ht : ∀ z : E, z^m=1 → (v P)^t < v (cleval (s^2) z))
    (hU : ¬ IsSquare (sourceResultant (s^2) m : ℚ_[p])) :
    ¬ IsSquare (Yamamura.truncatedLog (s^2)).discr := by
  have hs0 : 0<s := by omega
  have hn0 : 0<s^2 := by positivity
  have hn4 : s^2%4=1 := by
    have h : s=2*(s/2)+1 := by omega
    conv_lhs => rw [h]
    rw [show (2*(s/2)+1)^2=4*((s/2)^2+s/2)+1 by ring]
    omega
  obtain ⟨z,hz,hR⟩ := resultant_squareClass_on_fibers m a e t hm hp3 hmp ha
    (hn ▸ hlo) hat (hn ▸ ht)
  rw [← hn,sourceResultant_eq_actual_critical _ hn0] at hR
  intro hsq
  have hI := isSquare_int_of_isSquare_discr_mod_four_one hn4 hsq
  have hQ := hI.map (Int.castRingHom ℚ_[p])
  simp only [map_mul,Int.coe_castRingHom,Nat.cast_pow] at hQ
  rw [hR] at hQ
  let A : ℚ_[p] := (s : ℚ_[p])*z
  let U : ℚ_[p] := (sourceResultant (s^2) m : ℤ)
  have hE : (s : ℚ_[p])^2*(z*z*U)=A*A*U := by unfold A; ring
  change IsSquare ((s : ℚ_[p])^2*(z*z*U)) at hQ
  rw [hE] at hQ
  have ha0 : A≠0 := mul_ne_zero (Nat.cast_ne_zero.mpr hs0.ne') hz
  have hS := hQ.div (IsSquare.mul_self A)
  apply hU
  rw [mul_div_cancel_left₀ _ (mul_ne_zero ha0 ha0)] at hS
  exact hS

end Yamamura.Research.RamifiedActualFiberDiscr
