module

public import Yamamura.Research.BandResultantIntegration
import Mathlib.Tactic
import Mathlib.Data.Nat.Sqrt

@[expose] public section

open Polynomial

namespace Yamamura.Research.BandElevenDyadicScales
open BandResultantCompression
private local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private theorem quadratic :
    monicBand 11 3 = (X-C 1)*(X-C 3) := by
  unfold monicBand
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one]
  simp only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_one,inv_one,map_one,pow_zero,pow_one,mul_one]
  simp only [mul_add,mul_one,← mul_assoc,← C_mul]
  have h3 : (3 : ZMod 11) * 3⁻¹ = 1 := mul_inv_cancel₀ (by decide)
  have h2 : (3 : ZMod 11) * 2⁻¹ = -(1+3) := by
    rw [← div_eq_mul_inv]
    exact (div_eq_iff (by decide)).2 (by decide)
  rw [h3,h2,map_neg,map_add,map_one]
  ring

private theorem eval_three (d : ℕ) (h : (d+1)%5=4) :
    (geom (ZMod 11) d).eval 3 = 7 := by
  apply mul_right_cancel₀ (by decide : (3 : ZMod 11)-1 ≠ 0)
  have he : (geom (ZMod 11) d).eval 3 * (3-1) = (3 : ZMod 11)^(d+1)-1 := by
    simpa only [geom,eval_finsetSum,eval_pow,eval_X] using geom_sum_mul (3 : ZMod 11) (d+1)
  rw [he, show d+1=5*((d+1)/5)+4 by omega,pow_add,pow_mul,
    show (3 : ZMod 11)^5=1 by decide,one_pow,one_mul]
  decide

/-- When the geometric exponent is 4 mod 5, evaluate the actual monic
quadratic resultant at its two distinct roots, including the root 1. -/
theorem small_three_eq (d : ℕ) (hd : 2≤d) (h : (d+1)%5=4) :
    (monicBand 11 3).resultant (fast (monicBand 11 3) (d+1)).2 2 2 =
      (d+1 : ℕ) * (7 : ZMod 11) := by
  obtain ⟨hmon,hdeg⟩ := monicBand_monic_degree (p:=11) (by decide : 0<3) (by decide)
  rw [fast_geom_remainder _ hmon]
  have hg := geom_natDegree (K:=ZMod 11) d
  have hred := resultant_modByMonic_small (monicBand 11 3) (geom (ZMod 11) d) hmon
    (by rw [hdeg,hg]; exact hd)
  rw [hdeg,hg] at hred
  rw [← hred,quadratic]
  have hmul := resultant_mul_left (X-C (1 : ZMod 11)) (X-C 3) (geom (ZMod 11) d) d hg.le
  simp only [natDegree_X_sub_C, Nat.reduceAdd, resultant_X_sub_C_left _ _ _ hg.le] at hmul
  rw [hmul,eval_three d h]
  simp [geom]

private theorem odd_square_mod4 (s : ℕ) (hs : s%2=1) : s^2%4=1 := by
  have he : s=2*(s/2)+1 := by omega
  conv_lhs => rw [he]
  rw [show (2*(s/2)+1)^2=4*((s/2)^2+s/2)+1 by ring]
  omega

/-- One fixed prime certifies every odd square in a third 11-adic band
whose root is nonzero modulo 11 and is 2 or 3 modulo 5. -/
theorem discr_nonsquare_three (e s : ℕ) (he : 1≤e)
    (hs : s%2=1) (h11 : s%11≠0) (h5 : s%5=2 ∨ s%5=3)
    (hlo : 3*11^e≤s^2) (hhi : s^2<4*11^e) :
    ¬ IsSquare (Yamamura.truncatedLog (s^2)).discr := by
  let n := s^2
  have ht : 0<11^e := by positivity
  have h3 : 3 ≤ n := by dsimp [n]; nlinarith
  have hn : n-1+1=n := by omega
  have hnp : n%5=4 := by
    change s^2%5=4
    rw [pow_two, Nat.mul_mod]
    rcases h5 with h | h <;> rw [h]
  have hm : n/11^e=3 := by
    apply Nat.le_antisymm
    · have hl : n/11^e < 4 := (Nat.div_lt_iff_lt_mul ht).2 hhi
      exact Nat.le_of_lt_succ hl
    · exact (Nat.le_div_iff_mul_le ht).2 hlo
  apply discr_not_square_of_band_small (p:=11) (e:=e) (by decide) he
  · nlinarith
  · rw [pow_succ (11 : ℕ) e, Nat.mul_comm (11^e) 11]
    exact lt_trans hhi (Nat.mul_lt_mul_of_pos_right (by decide : 4<11) ht)
  · exact odd_square_mod4 s hs
  · dsimp only
    rw [hm]
    have hres := small_three_eq (n-1) (by omega) (by rwa [hn])
    rw [hn] at hres
    change ¬ IsSquare ((n : ZMod 11) * (monicBand 11 3).resultant
      (fast (monicBand 11 3) n).2 2 2)
    rw [hres]
    have hnonzero : (s : ZMod 11) ≠ 0 := by
      rw [ne_eq,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
      exact h11
    have hnonzeroN : (n : ZMod 11) ≠ 0 := by
      change ((s^2 : ℕ) : ZMod 11) ≠ 0
      rw [Nat.cast_pow]
      exact pow_ne_zero _ hnonzero
    intro hsq
    obtain ⟨x,hx⟩ := hsq
    apply (by decide : ¬ IsSquare (7 : ZMod 11))
    refine ⟨x/(n : ZMod 11),?_⟩
    field_simp
    linear_combination hx


private theorem linear : monicBand 11 2 = X-C (-2) := by
  unfold monicBand
  rw [Finset.sum_range_succ,Finset.sum_range_one]
  simp only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_one,inv_one,map_one,pow_zero,pow_one,mul_one]
  rw [mul_add,mul_one,←mul_assoc,←C_mul,mul_inv_cancel₀ (by decide : (2 : ZMod 11) ≠ 0),
     C_1,one_mul,map_neg,sub_neg_eq_add]
  ring

private theorem eval_neg_two (d : ℕ) (h : (d+1)%5=4) :
    (geom (ZMod 11) d).eval (-2) = 6 := by
  apply mul_right_cancel₀ (by decide : (-2 : ZMod 11)-1 ≠ 0)
  have he : (geom (ZMod 11) d).eval (-2) * (-2-1) = (-2 : ZMod 11)^(d+1)-1 := by
    simpa only [geom,eval_finsetSum,eval_pow,eval_X] using geom_sum_mul (-2 : ZMod 11) (d+1)
  rw [he,show d+1=5*((d+1)/5)+4 by omega,pow_add,pow_mul,
    show (-2 : ZMod 11)^5=1 by decide,one_pow,one_mul]
  decide

theorem small_two_eq (d : ℕ) (hd : 1≤d) (h : (d+1)%5=4) :
    (monicBand 11 2).resultant (fast (monicBand 11 2) (d+1)).2 1 1 = 6 := by
  obtain ⟨hmon,hdeg⟩ := monicBand_monic_degree (p:=11) (by decide : 0<2) (by decide)
  rw [fast_geom_remainder _ hmon]
  have hg := geom_natDegree (K:=ZMod 11) d
  have hred := resultant_modByMonic_small (monicBand 11 2) (geom (ZMod 11) d) hmon
    (by rw [hdeg,hg]; exact hd)
  rw [hdeg,hg] at hred
  rw [← hred,linear,resultant_X_sub_C_left _ _ _ hg.le,eval_neg_two d h]

theorem discr_nonsquare_two (e s : ℕ) (he : 1≤e)
    (hs : s%2=1) (h11 : s%11≠0) (h5 : s%5=2 ∨ s%5=3)
    (hlo : 2*11^e≤s^2) (hhi : s^2<3*11^e) :
    ¬ IsSquare (Yamamura.truncatedLog (s^2)).discr := by
  let n := s^2
  have ht : 0<11^e := by positivity
  have h2 : 2 ≤ n := by dsimp [n]; nlinarith
  have hn : n-1+1=n := by omega
  have hnp : n%5=4 := by
    change s^2%5=4
    rw [pow_two, Nat.mul_mod]
    rcases h5 with h | h <;> rw [h]
  have hm : n/11^e=2 := by
    apply Nat.le_antisymm
    · have hl : n/11^e < 3 := (Nat.div_lt_iff_lt_mul ht).2 hhi
      exact Nat.le_of_lt_succ hl
    · exact (Nat.le_div_iff_mul_le ht).2 hlo
  apply discr_not_square_of_band_small (p:=11) (e:=e) (by decide) he
  · nlinarith
  · rw [pow_succ (11 : ℕ) e, Nat.mul_comm (11^e) 11]
    exact lt_trans hhi (Nat.mul_lt_mul_of_pos_right (by decide : 3<11) ht)
  · exact odd_square_mod4 s hs
  · dsimp only
    rw [hm]
    have hres := small_two_eq (n-1) (by omega) (by rwa [hn])
    rw [hn] at hres
    change ¬ IsSquare ((n : ZMod 11) * (monicBand 11 2).resultant (fast (monicBand 11 2) n).2 1 1)
    rw [hres]
    have hnonzero : (s : ZMod 11) ≠ 0 := by
      rw [ne_eq,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
      exact h11
    intro hsq
    obtain ⟨x,hx⟩ := hsq
    change ((s^2 : ℕ) : ZMod 11)*6 = _ at hx
    rw [Nat.cast_pow] at hx
    apply (by decide : ¬ IsSquare (6 : ZMod 11))
    refine ⟨x/(s : ZMod 11),?_⟩
    field_simp
    linear_combination hx

/-- The same root congruences work across a full factor-two range. -/
theorem discr_nonsquare_two_or_three (e s : ℕ) (he : 1≤e)
    (hs : s%2=1) (h11 : s%11≠0) (h5 : s%5=2 ∨ s%5=3)
    (hlo : 2*11^e≤s^2) (hhi : s^2<4*11^e) :
    ¬ IsSquare (Yamamura.truncatedLog (s^2)).discr := by
  by_cases h : 3*11^e≤s^2
  · exact discr_nonsquare_three e s he hs h11 h5 h hhi
  · exact discr_nonsquare_two e s he hs h11 h5 hlo (Nat.lt_of_not_ge h)


private theorem dyadic_cut (q : ℕ) (hq : q≠0) :
    ∃ L k : ℕ, 2*q≤L ∧ L≤4*q ∧
      ∀ n : ℕ, L≤n → 20*n≤20*L+q →
        n<4*q ∧ 6*2^k≤4*n ∧ 4*n<7*2^k := by
  let j := q.log2
  let m := 2^j
  have hm : m≤q := Nat.log2_self_le hq
  have hqm : q<2*m := by
    simpa only [pow_succ, Nat.mul_comm] using (Nat.lt_log2_self (n:=q))
  by_cases hsmall : 10*m≤6*q
  · use 6*m,j+2
    refine ⟨by omega, by omega, ?_⟩
    intro n hl hn
    have he : 2^(j+2)=4*m := by rw [pow_add]; change m*4=4*m; omega
    rw [he]
    omega
  · by_cases h : 2*q≤3*m
    · use 3*m,j+1
      refine ⟨h, by omega, ?_⟩
      intro n hl hn
      have he : 2^(j+1)=2*m := by rw [pow_succ]; change m*2=2*m; omega
      rw [he]
      omega
    · use 2*q,j+1
      refine ⟨le_rfl,by omega,?_⟩
      intro n hl hn
      have he : 2^(j+1)=2*m := by rw [pow_succ]; change m*2=2*m; omega
      rw [he]
      omega

/-- A root in the required congruence class always fits in the dyadic cut
once the scale is large. The argument is integer-only. -/
private theorem progression_in_cut (q L : ℕ) (hq : 14641^2≤q) (hL : L≤4*q) :
    ∃ s : ℕ, ∀ j≤q.sqrt/55000,
      (s+110*j)%110=7 ∧ L≤(s+110*j)^2 ∧ 20*(s+110*j)^2≤20*L+q := by
  let r := q.sqrt
  let x := L.sqrt
  have hr : 14641≤r := Nat.le_sqrt'.2 hq
  have hrlo : r^2≤q := Nat.sqrt_le' q
  have hrhi : q<(r+1)^2 := Nat.lt_succ_sqrt' q
  have hxlo : x^2≤L := Nat.sqrt_le' L
  have hxhi : L<(x+1)^2 := Nat.lt_succ_sqrt' L
  have hxsmall : x≤2*r+1 := by
    have h : L < (2*(r+1))^2 := by nlinarith
    have hh := Nat.sqrt_lt'.2 h
    omega
  let s := 110*(x/110+1)+7
  have hslo : x+1≤s := by dsimp [s]; omega
  have hshi : s≤x+117 := by dsimp [s]; omega
  refine ⟨s,?_⟩
  intro j hj
  change j≤r/55000 at hj
  have he : 55000*j≤r := by
    have h := (Nat.le_div_iff_mul_le (by decide : 0<55000)).1 hj
    omega
  have hlarge : 100*(s+110*j)≤100*x+r := by omega
  have hpow := Nat.pow_le_pow_left hlarge 2
  have hxmul := Nat.mul_le_mul_right r hxsmall
  have hrmul := Nat.mul_le_mul_right r (show 3≤r by omega)
  have hsmall : 20*(s+110*j)^2≤20*L+q := by nlinarith
  refine ⟨by dsimp [s]; omega, le_trans hxhi.le (Nat.pow_le_pow_left (by omega) 2), hsmall⟩

/-- One explicit progression in the same hard dyadic quarter at every
11-adic scale e≥8. No density, prime-gap or GRH inputs. -/
theorem hard_odd_square_progression_in_every_scale (e : ℕ) (he : 8≤e) :
    ∃ s k : ℕ, ∀ j≤(11^e).sqrt/55000,
      (s+110*j)%110=7 ∧ 2*11^e≤(s+110*j)^2 ∧ (s+110*j)^2<4*11^e ∧
      6*2^k≤4*(s+110*j)^2 ∧ 4*(s+110*j)^2<7*2^k ∧
      ¬ IsSquare (Yamamura.truncatedLog ((s+110*j)^2)).discr := by
  let q := 11^e
  have hq : 14641^2≤q := by
    change 11^8≤11^e
    exact Nat.pow_le_pow_right (by decide) he
  obtain ⟨L,k,hlo,hhi,hcut⟩ := dyadic_cut q (by omega)
  obtain ⟨s,hprog⟩ := progression_in_cut q L hq hhi
  refine ⟨s,k,?_⟩
  intro j hj
  obtain ⟨hs,hsL,hsp⟩ := hprog j hj
  obtain ⟨hsq,hdklo,hdkhi⟩ := hcut ((s+110*j)^2) hsL hsp
  have hsl : 2*11^e≤(s+110*j)^2 := le_trans hlo hsL
  refine ⟨hs,hsl,hsq,hdklo,hdkhi,?_⟩
  exact discr_nonsquare_two_or_three e (s+110*j) (by omega) (by omega)
    (by omega) (Or.inl (by omega)) hsl hsq

/-- In particular, each scale contains at least one certified hard square. -/
theorem hard_odd_square_in_every_scale (e : ℕ) (he : 8≤e) :
    ∃ s k : ℕ, s%110=7 ∧ 2*11^e≤s^2 ∧ s^2<4*11^e ∧
      6*2^k≤4*s^2 ∧ 4*s^2<7*2^k ∧
      ¬ IsSquare (Yamamura.truncatedLog (s^2)).discr := by
  obtain ⟨s,k,h⟩ := hard_odd_square_progression_in_every_scale e he
  exact ⟨s,k, by simpa only [Nat.mul_zero,Nat.add_zero] using h 0 (Nat.zero_le _)⟩

end Yamamura.Research.BandElevenDyadicScales
