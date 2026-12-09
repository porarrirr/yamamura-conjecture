module

public import Yamamura.Research.ElevenFifthLinearEval
public import Yamamura.Research.CubeNormArithmetic
import all Yamamura.Research.PAdicBandReduction
import Mathlib.Tactic

@[expose] public section

namespace Yamamura.Research.ElevenFifthCubeEval

open Polynomial Finset
open ElevenFifthSingularDigits ElevenFifthLinearEval CubeNormArithmetic PAdicBandReduction
local instance : Fact (1 < (121:ℕ)) := ⟨by decide⟩

private theorem pow_mod_three (j : ℕ) : 11^j%3=1 ∨ 11^j%3=2 := by
  induction j with
  | zero => decide
  | succ j ih =>
      rw [pow_succ,Nat.mul_mod]
      rcases ih with h|h <;> rw [h] <;> decide

private theorem pow_period_three {R : Type*} [Monoid R] (x : R) (h : x^3=1) (j : ℕ) :
    x^j=x^(j%3) := by
  conv_lhs => rw [← Nat.mod_add_div j 3,pow_add,pow_mul,h,one_pow,mul_one]

private theorem eval_cubePower {R : Type*} [CommRing R] (z : R)
    (hz : z^2+z+1=0) (ht : z^3=1) (j : ℕ) :
    z^j=(cubePower j).1+(cubePower j).2*z := by
  rw [pow_period_three z ht j]
  have h : j%3=0 ∨ j%3=1 ∨ j%3=2 := by omega
  rcases h with h|h|h <;> simp [cubePower,h] 
  linear_combination hz

private def finitePrefixSum (first swap : Bool) (b : Fin 11) : ZMod 121 × ZMod 121 :=
  ((if first then 11 else 0) +
      ∑ k ∈ range (55+b.val),
        (activeCoeff (k+1) : ZMod 121) *
          ((cubePower ((if swap then 2 else 1)*(k+1))).1 : ZMod 121),
    ∑ k ∈ range (55+b.val),
        (activeCoeff (k+1) : ZMod 121) *
          ((cubePower ((if swap then 2 else 1)*(k+1))).2 : ZMod 121))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem finitePrefix_correct : ∀ first swap b,
    finitePrefixSum first swap b =
      (↑(cubePrefix first swap b).1,↑(cubePrefix first swap b).2) := by
  decide +kernel

private theorem cube_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (cubePoly R).map f=cubePoly S := by simp [cubePoly,Polynomial.map_add,Polynomial.map_pow]

/-- The actual two coordinates of the cleared polynomial modulo 11²,
reduced by the monic primitive cube-root polynomial. -/
theorem cleared_cube_remainder (e n : ℕ) (he : 1≤e)
    (hlo : 5*11^e≤n) (hhi : n<6*11^e)
    (b : Fin 11) (hb : 55+b.val=n/11^(e-1)) :
    let R := ZMod 121
    let F := (clearedTruncatedLog n).map (Int.castRingHom R)
    let u : R := ↑(lcmRange n/11^e)
    let a := cubePrefix (decide (e=1)) (decide (11^(e-1)%3=2)) b
    F %ₘ cubePoly R = C (u*a.1)+C (u*a.2)*X := by
  dsimp only
  let R := ZMod 121
  let H := cubePoly R
  let f := AdjoinRoot.mk H
  let z := f X
  let a := cubePrefix (decide (e=1)) (decide (11^(e-1)%3=2)) b
  let u : R := ↑(lcmRange n/11^e)
  let L : R[X] := C (u*a.1)+C (u*a.2)*X
  obtain ⟨hd,hm⟩ := cube_degree_monic R
  have hz : z^2+z+1=0 := by
    have hh : f (X^2+X+1)=0 := AdjoinRoot.mk_self (f:=H)
    rw [map_add,map_add,map_pow,map_one] at hh
    exact hh
  have ht : z^3=1 := by linear_combination (z-1)*hz
  have hx : z^(11^(e-1))=z^(if decide (11^(e-1)%3=2) then 2 else 1) := by
    rw [pow_period_three z ht]
    rcases pow_mod_three (e-1) with h|h <;> simp [h]
  let i : R →+* AdjoinRoot H := f.comp (C : R →+* R[X])
  have hi (x : R) : f (C x) = i x := rfl
  have hlinear : f ((clearedTruncatedLog n).map (Int.castRingHom R))=f L := by
    rw [cleared_prefix_poly e n he hlo hhi,← hb]
    simp only [map_mul,map_add,map_sum,map_pow,hi,L]
    let B := range (55+b.val)
    let c (k : ℕ) : R := ↑(activeCoeff (k+1))
    let v (k : ℕ) := cubePower ((if decide (11^(e-1)%3=2) then 2 else 1)*(k+1))
    let E : R := if decide (e=1) then 11 else 0
    change i u * (i E + ∑ k ∈ B, i (c k)*z^((k+1)*11^(e-1))) =
      i u*i (a.1:R)+i u*i (a.2:R)*z
    have hpow (k : ℕ) :
        z^((k+1)*11^(e-1)) =
          i ((v k).1:R) + i ((v k).2:R)*z := by
      rw [Nat.mul_comm (k+1),pow_mul,hx,← pow_mul,eval_cubePower z hz ht]
      simp only [map_intCast,v]
    simp only [hpow,mul_add,← mul_assoc,Finset.sum_add_distrib,← Finset.sum_mul,
      ← map_mul,← map_sum]
    have hfc := congrArg Prod.fst (finitePrefix_correct (decide (e=1)) (decide (11^(e-1)%3=2)) b)
    have hsc := congrArg Prod.snd (finitePrefix_correct (decide (e=1)) (decide (11^(e-1)%3=2)) b)
    change (if decide (e=1) then 11 else 0)+∑ k ∈ B, c k*((v k).1:R)=(a.1:R) at hfc
    change ∑ k ∈ B, c k*((v k).2:R)=(a.2:R) at hsc
    have hEc : E=(if decide (e=1) then 11 else 0) := rfl
    rw [hsc]
    rw [hEc,← add_assoc,← map_add,← mul_add,hfc]
  have hr := congrArg (AdjoinRoot.modByMonicHom hm) hlinear
  change ((clearedTruncatedLog n).map (Int.castRingHom R)) %ₘ H = L %ₘ H at hr
  have hdeg : L.natDegree≤1 := by
    apply (natDegree_add_le _ _).trans
    have hh : (C (u*a.2)*X : R[X]).natDegree ≤ (C (u*a.2) : R[X]).natDegree + (X : R[X]).natDegree := natDegree_mul_le
    simp only [natDegree_X,natDegree_C,zero_add] at hh ⊢
    omega
  have hL : L %ₘ H=L := (modByMonic_eq_self_iff hm).2 ((degree_le_natDegree (p:=L)).trans_lt (by
    change (L.natDegree : WithBot ℕ) < H.degree
    rw [degree_eq_natDegree hm.ne_zero,hd]
    exact_mod_cast (show L.natDegree<2 by omega)))
  exact hr.trans hL

end Yamamura.Research.ElevenFifthCubeEval
