import Yamamura.Research.BandTwoPositiveProbes

set_option autoImplicit false

namespace Yamamura.Research.CRTSampleUnrestricted

open Polynomial BandTwoAngular BandTwoPositiveProbes TruncatedLogConductorProduct

private local instance : Fact (Nat.Prime 83) := ⟨by decide⟩

private def S : ℕ := 45154379755893

private theorem geometric_residue :
    ¬ IsSquare ((geom (ZMod 83) (S*S)).eval (-2)) := by
  rw [geom, eval_geom_sum, geom_sum_eq (by decide : (-2 : ZMod 83) ≠ 1)]
  have hT : (-2 : ZMod 83)^82 = 1 := by decide
  rw [show S*S = 43+82*24864853794382921734978383 by decide,
    pow_add,pow_mul,hT,one_pow,mul_one]
  have hV : (((-2 : ZMod 83)^43-1)/(-2-1)) = 82 :=
    (div_eq_iff (by decide : (-2-1 : ZMod 83) ≠ 0)).mpr (by decide)
  rw [hV]
  decide

/-- The unrestricted probe 83 detects the exact CRT sample of #547,
and all its ramified square inflations. -/
theorem all_crt_sample_tower (a : ℕ) :
    let n := (45154379755893 * 83^a)*(45154379755893 * 83^a)
    ∃ r : ℕ, r.Prime ∧ r ≠ 83 ∧ Odd ((conductorProduct n).natAbs.factorization r) ∧
      ¬ IsSquare (Yamamura.truncatedLog n).discr := by
  let s := S*83^a
  have hs : Odd s := (show Odd S by decide).mul ((show Odd (83 : ℕ) by decide).pow)
  have hN : (S*83^a)*(S*83^a) = (S*S)*83^(2*a) := by
    rw [show 2*a=a+a by omega,pow_add]
    ring
  have hL : 2*83^(14+2*a) ≤ s*s := by
    change _ ≤ (S*83^a)*(S*83^a)
    rw [hN,pow_add,←mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide)
  have hU : s*s < 3*83^(14+2*a) := by
    change (S*83^a)*(S*83^a) < _
    rw [hN,pow_add,←mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
  apply actual_witness_of_geom (p:=83) (e:=14+2*a) (s:=s) (by decide) hs (by omega) hL hU
  have ht : ordCompl[83] s = S := by
    unfold s
    rw [mul_comm]
    exact Nat.ordCompl_pow_mul_of_not_dvd _ (by decide) (by decide)
  rw [ht]
  exact geometric_residue

theorem crt_sample_strict_q3 :
    let n := 45154379755893*45154379755893
    6*2^90 < 4*n ∧ 4*n < 7*2^90 ∧ ¬ IsSquare (Yamamura.truncatedLog n).discr := by
  have h := all_crt_sample_tower 0
  simp only [pow_zero,mul_one] at h
  obtain ⟨_,_,_,_,h⟩ := h
  exact ⟨by decide,by decide,h⟩

end Yamamura.Research.CRTSampleUnrestricted
