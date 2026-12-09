module

public import Yamamura.Research.ElevenOddOrbits
public import Yamamura.Research.PAdicBandReduction
import all Yamamura.Research.PAdicBandReduction
import Mathlib.Tactic

@[expose] public section

namespace Yamamura.Research.ElevenTwoLayerPrefix

open Polynomial Finset ElevenOddOrbits
open PAdicBandReduction

private theorem prime11 : Nat.Prime 11 := by decide

private theorem coeff_off (e n k : ℕ) (he : 1≤e) (hlo : 11^e≤n)
    (hk : 1≤k) (hkn : k≤n) (hne : ¬ 11^(e-1)∣k) :
    121∣lcmRange n/k := by
  have hL0 : lcmRange n≠0 := (lcmRange_pos n).ne'
  have hk0 : k≠0 := by omega
  have hkd := dvd_lcmRange hk hkn
  have hmul := Nat.div_mul_cancel hkd
  have hd0 : lcmRange n/k≠0 := by intro hz; rw [hz,zero_mul] at hmul; exact hL0 hmul.symm
  have hL := (prime11.pow_dvd_iff_le_factorization hL0).1
    (prime_pow_dvd_lcmRange prime11 hlo)
  have hK : k.factorization 11<e-1 := by
    by_contra! h
    exact hne ((prime11.pow_dvd_iff_le_factorization hk0).2 h)
  have hf : (lcmRange n).factorization 11 =
      (lcmRange n/k).factorization 11+k.factorization 11 := by
    nth_rw 1 [← hmul]
    rw [Nat.factorization_mul hd0 hk0,Finsupp.add_apply]
  exact (prime11.pow_dvd_iff_le_factorization hd0).2 (by omega : 2≤_)

private theorem inv_check_ring (d : ℕ) (hd : d<99) (hne : d%11≠0) :
    (d : ZMod 121) * (inverseSmall d : ZMod 121)=1 := by
  rw [← Nat.cast_mul,← ZMod.natCast_mod,inverseSmall_check ⟨d,hd⟩ hne,Nat.cast_one]

private theorem coeff_active (Q L u k : ℕ) (hq : 0<Q)
    (hL : L=u*11*Q) (hkd : k*Q∣L) (hk : 0<k) (hki : k<99) :
    ((L/(k*Q) : ℕ) : ZMod 121) = (u : ZMod 121)*(coefficient k : ZMod 121) := by
  have hmul : L/(k*Q)*k=u*11 := by
    apply Nat.eq_of_mul_eq_mul_right hq
    rw [Nat.mul_assoc,Nat.div_mul_cancel hkd,← hL]
  have hcast := congrArg (fun x : ℕ => (x : ZMod 121)) hmul
  rw [Nat.cast_mul,Nat.cast_mul] at hcast
  unfold coefficient
  by_cases hz : k%11=0
  · rw [ite_eq_left hz]
    have hkd1 : (k/11)*11=k := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hz)
    have hmul' : L/(k*Q)*(k/11)=u := by
      apply Nat.eq_of_mul_eq_mul_right (by decide : 0<11)
      rwa [Nat.mul_assoc,hkd1]
    have hcast' := congrArg (fun x : ℕ => (x : ZMod 121)) hmul'
    rw [Nat.cast_mul] at hcast'
    have hu := inv_check_ring (k/11) (by omega) (by omega)
    rw [← hcast',mul_assoc,hu,mul_one]
  · rw [ite_eq_right hz,Nat.cast_mul,← mul_assoc,← hcast,mul_assoc,inv_check_ring k hki hz,mul_one]

/-- Actual two-layer polynomial modulo 11², without specializing the evaluation point. -/
theorem cleared_prefix_poly (e n : ℕ) (he : 1≤e)
    (hlo : 11^e≤n) (hhi : n<9*11^e) :
    let Q := 11^(e-1)
    (clearedTruncatedLog n).map (Int.castRingHom (ZMod 121)) =
      C ((lcmRange n/11^e : ℕ) : ZMod 121) *
        (C ((if decide (e=1) then (11:ℕ) else 0):ZMod 121) +
          ∑ j ∈ range (n/Q), C (↑(coefficient (j+1)) : ZMod 121) * X^((j+1)*Q)) := by
  dsimp only
  let Q := 11^(e-1)
  let u := lcmRange n/11^e
  have hQ : 0<Q := by dsimp [Q]; positivity
  have heQ : 11^e=11*Q := by dsimp [Q]; rw [← pow_succ',Nat.sub_add_cancel he]
  have hLo : 11^e≤n := by omega
  have hL : lcmRange n=u*11*Q := by
    rw [mul_assoc,← heQ]
    exact (Nat.div_mul_cancel (prime_pow_dvd_lcmRange prime11 hLo)).symm
  have hHiM : n/Q<99 := (Nat.div_lt_iff_lt_mul hQ).2 (by rw [heQ] at hhi; omega)
  change _ = C (u : ZMod 121) *
    (C ((if decide (e=1) then (11:ℕ) else 0):ZMod 121) +
       ∑ j ∈ range (n/Q), C (↑(coefficient (j+1)) : ZMod 121) * X^((j+1)*Q))
  rw [mul_add,Finset.mul_sum,← C_mul]
  unfold clearedTruncatedLog
  simp only [Polynomial.map_add,Polynomial.map_sum,Polynomial.map_C,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_X,Int.coe_castRingHom,Int.cast_natCast]
  have hconst : (lcmRange n : ZMod 121) =
      (u : ZMod 121)*((if decide (e=1) then (11:ℕ) else 0):ZMod 121) := by
    rw [hL,Nat.cast_mul,Nat.cast_mul]
    by_cases h : e=1
    · subst e
      simp [Q]
    · have hzero : ((11 : ℕ) : ZMod 121)*(Q : ZMod 121)=0 := by
        rw [← Nat.cast_mul,← heQ,ZMod.natCast_eq_zero_iff]
        exact pow_dvd_pow 11 (by omega : 2≤e)
      rw [mul_assoc,hzero]
      simp [h]
  rw [hconst]
  congr 1
  have hfilter :
      ∑ k ∈ range n, C (↑(lcmRange n/(k+1)) : ZMod 121)*(X:(ZMod 121)[X])^(k+1) =
        ∑ k ∈ (range n).filter (fun k => Q∣k+1),
          C (↑(lcmRange n/(k+1)) : ZMod 121)*(X:(ZMod 121)[X])^(k+1) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := mem_range.mp hk
    split_ifs with hd
    · rfl
    · have hz : (↑(lcmRange n/(k+1)) : ZMod 121)=0 :=
        (ZMod.natCast_eq_zero_iff _ _).2 (coeff_off e n (k+1) he hLo (by omega) (by omega) hd)
      rw [hz,C_0,zero_mul]
  rw [hfilter]
  symm
  refine Finset.sum_bij (fun j _ => (j+1)*Q-1) ?_ ?_ ?_ ?_
  · intro j hj
    have hj' := mem_range.mp hj
    have hle : (j+1)*Q≤n := (Nat.le_div_iff_mul_le hQ).1 hj'
    have hp : 1≤(j+1)*Q := Nat.mul_pos (by omega) hQ
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    rw [Nat.sub_add_cancel hp]
    exact dvd_mul_left Q (j+1)
  · intro j1 _ j2 _ heq
    have h1 : 1≤(j1+1)*Q := Nat.mul_pos (by omega) hQ
    have h2 : 1≤(j2+1)*Q := Nat.mul_pos (by omega) hQ
    have hm : (j1+1)*Q=(j2+1)*Q := by omega
    have hh := Nat.eq_of_mul_eq_mul_right hQ hm
    omega
  · intro k hk
    obtain ⟨hk',⟨c,hc⟩⟩ := mem_filter.mp hk
    have hk'' := mem_range.mp hk'
    have hcp : 0<c := Nat.pos_of_ne_zero (fun hz => by
      rw [hz,mul_zero] at hc
      omega)
    have hcl : c≤n/Q := (Nat.le_div_iff_mul_le hQ).2 (by rw [mul_comm,← hc]; omega)
    refine ⟨c-1,mem_range.mpr (by omega),?_⟩
    rw [Nat.sub_add_cancel hcp,mul_comm,← hc]
    omega
  · intro j hj
    have hj' := mem_range.mp hj
    have hle : (j+1)*Q≤n := (Nat.le_div_iff_mul_le hQ).1 hj'
    have hp : 1≤(j+1)*Q := Nat.mul_pos (by omega) hQ
    rw [Nat.sub_add_cancel hp,coeff_active Q _ u (j+1) hQ hL (dvd_lcmRange hp hle)
      (by omega) (by omega),C_mul]
    ring


end Yamamura.Research.ElevenTwoLayerPrefix
