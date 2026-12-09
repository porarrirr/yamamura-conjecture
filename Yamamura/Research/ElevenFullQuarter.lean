module
public import Yamamura.Research.BandElevenDyadicScales
public import Yamamura.Research.BandExecutableCertificate
public import Yamamura.Research.BandResultantIntegration
import Mathlib.Tactic

@[expose] public section

namespace Yamamura.Research.ElevenFullQuarter
open Polynomial BandExecutableCertificate BandResultantCompression EuclideanResultant

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- A simultaneous quotient certificate for X^T and G_T gives a period
without needing coprimality or an extra characteristic factor. -/
theorem fast_snd_period_of_pair {K : Type*} [CommRing K]
    (H : K[X]) (hH : H.Monic) (T : ℕ)
    (hpow : (fast H T).1=1) (hgeom : (fast H T).2=0) (n : ℕ) :
    (fast H n).2=(fast H (n%T)).2 := by
  let f := AdjoinRoot.mk H
  let x := f X
  have hmk (k : ℕ) : f (fast H k).2 = geometric x k := by
    simpa only [geometric,map_sum,map_pow,f,x] using (fast_correct_quotient H hH k).2
  have hx : x^T=1 := by
    have h := (fast_correct_quotient H hH T).1
    rw [hpow,map_one,map_pow] at h
    exact h.symm
  have hz : geometric x T=0 := by simpa only [hgeom,map_zero] using (hmk T).symm
  have hp : geometric x n = geometric x (n%T) := by
    conv_lhs => rw [← Nat.mod_add_div n T]
    rw [geometric_add,geometric_mul_of_pow_eq_one _ _ hx,hz,mul_zero,mul_zero,add_zero]
  have he : f (fast H n).2 = f (fast H (n%T)).2 := by rw [hmk,hmk,hp]
  simpa only [f,AdjoinRoot.modByMonicHom_mk,fast_second_reduced H hH] using
    congrArg (AdjoinRoot.modByMonicHom hH) he

private theorem checked_pair_four :
    fast (monicBand 11 4) 120 = (1,0) := by
  let bs := bandTail 11 4
  have h := represent_fast bs (by simp [bs]) 120
  rw [polynomial_band (p:=11) 4 (by decide) (by decide)] at h
  have hv : listFast bs 120 = ([1],[]) := by decide +kernel
  rw [hv] at h
  have hh : represent (([1],[]) : List (ZMod 11) × List (ZMod 11)) = (1,0) := by
    simp [represent,polynomial]
  rw [hh] at h
  exact h.symm

/-- The actual monic cubic norm in band four at 11 is 6 whenever the
geometric exponent is 9 mod 120. -/
theorem small_four_eq (n : ℕ) (h : n%120=9) :
    (monicBand 11 4).resultant (fast (monicBand 11 4) n).2 3 3 = 6 := by
  have hm := (monicBand_monic_degree (p:=11) (by decide : 0<4) (by decide)).1
  have hp := fast_snd_period_of_pair _ hm 120 (congrArg Prod.fst checked_pair_four)
    (congrArg Prod.snd checked_pair_four)
  have hs : (fast (monicBand 11 4) n).2 = (fast (monicBand 11 4) 489).2 := by
    rw [hp n,hp 489,h]
  rw [hs]
  have h489 := bandResidue_eq (p:=11) 2 489 (by decide) (by decide)
  change bandResidue 11 2 489 =
    (monicBand 11 4).resultant (fast (monicBand 11 4) 489).2 3 3 at h489
  rw [← h489]
  decide +kernel

/-- The fourth band adds a third exact range under the same congruence
class of the root. -/
theorem discr_nonsquare_four (e s : ℕ) (he : 1≤e)
    (h11 : s%11≠0) (h : s^2%120=9)
    (hlo : 4*11^e≤s^2) (hhi : s^2<5*11^e) :
    ¬ IsSquare (Yamamura.truncatedLog (s^2)).discr := by
  let n := s^2
  have ht : 0<11^e := by positivity
  have hm : n/11^e=4 := by
    apply Nat.le_antisymm
    · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul ht).2 hhi)
    · exact (Nat.le_div_iff_mul_le ht).2 hlo
  apply discr_not_square_of_band_small (p:=11) (e:=e) (by decide) he
  · nlinarith
  · rw [pow_succ (11 : ℕ) e, Nat.mul_comm (11^e) 11]
    exact lt_trans hhi (Nat.mul_lt_mul_of_pos_right (by decide : 5<11) ht)
  · omega
  · dsimp only
    rw [hm]
    change ¬ IsSquare ((n : ZMod 11) *
      (monicBand 11 4).resultant (fast (monicBand 11 4) n).2 3 3)
    rw [small_four_eq n h]
    have hu : (s : ZMod 11) ≠ 0 := by
      rw [ne_eq,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
      exact h11
    rintro ⟨y,hy⟩
    change ((s^2 : ℕ) : ZMod 11)*6 = y*y at hy
    rw [Nat.cast_pow] at hy
    apply (by decide : ¬ IsSquare (6 : ZMod 11))
    refine ⟨y/(s : ZMod 11),?_⟩
    field_simp
    linear_combination hy

theorem discr_nonsquare_two_three_four (e s : ℕ) (he : 1≤e)
    (hs : s%2=1) (h11 : s%11≠0) (hn : s^2%120=9)
    (hlo : 2*11^e≤s^2) (hhi : s^2<5*11^e) :
    ¬ IsSquare (Yamamura.truncatedLog (s^2)).discr := by
  by_cases hb : s^2<4*11^e
  · apply BandElevenDyadicScales.discr_nonsquare_two_or_three e s he hs h11 ?_ hlo hb
    have h : s^2%5=4 := by omega
    rw [pow_two,Nat.mul_mod] at h
    have vals : s%5=0 ∨ s%5=1 ∨ s%5=2 ∨ s%5=3 ∨ s%5=4 := by omega
    rcases vals with h0|h1|h2|h3|h4
    · simp [h0] at h
    · simp [h1] at h
    · exact Or.inl h2
    · exact Or.inr h3
    · simp [h4] at h
  · exact discr_nonsquare_four e s he h11 hn (Nat.le_of_not_gt hb) hhi


private theorem full_dyadic_cut (q : ℕ) (hq : q≠0) :
    ∃ L k : ℕ, 4*L=6*2^k ∧ 2*q≤L ∧ L≤4*q ∧ q≤2^k ∧ 7*2^k≤20*q := by
  let j := q.log2
  let m := 2^j
  have hm : m≤q := Nat.log2_self_le hq
  have hqm : q<2*m := by
    simpa only [pow_succ, Nat.mul_comm] using (Nat.lt_log2_self (n:=q))
  by_cases h : 4*q≤6*m
  · refine ⟨3*m,j+1,?_⟩
    have he : 2^(j+1)=2*m := by rw [pow_succ]; change m*2=2*m; omega
    rw [he]
    omega
  · refine ⟨6*m,j+2,?_⟩
    have he : 2^(j+2)=4*m := by rw [pow_add]; change m*4=4*m; omega
    rw [he]
    omega

private theorem square_nine_of_root (s : ℕ) (hs : s%30=3 ∨ s%30=27) :
    s^2%120=9 := by
  have h : (s%120)%30=s%30 := Nat.mod_mod_of_dvd _ (by decide)
  have hj : s%120=3 ∨ s%120=27 ∨ s%120=33 ∨ s%120=57 ∨
      s%120=63 ∨ s%120=87 ∨ s%120=93 ∨ s%120=117 := by omega
  rw [pow_two,Nat.mul_mod]
  rcases hj with h|h|h|h|h|h|h|h <;> rw [h]

/-- At every positive 11-adic scale there is a full hard dyadic quarter
whose eligible composite-root congruence classes all have a witness. -/
theorem full_quarter_at_every_eleven_scale (e : ℕ) (he : 1≤e) :
    ∃ k : ℕ, 8*11^e≤6*2^k ∧ 7*2^k≤20*11^e ∧
      ∀ s : ℕ, (s%30=3 ∨ s%30=27) → s%11≠0 →
        6*2^k≤4*s^2 → 4*s^2<7*2^k →
        ¬ IsSquare (Yamamura.truncatedLog (s^2)).discr := by
  obtain ⟨L,k,hL,hlo,_,_,hhi⟩ := full_dyadic_cut (11^e) (by positivity)
  refine ⟨k,by omega,hhi,?_⟩
  intro s hs h11 hd1 hd2
  exact discr_nonsquare_two_three_four e s he (by omega) h11 (square_nine_of_root s hs)
    (by omega) (by omega)

private theorem progression_in_full_cut (q L : ℕ) (hq : 14641^2≤q) (hL : L≤4*q) :
    ∃ s : ℕ, ∀ j≤q.sqrt/200000,
      (s+330*j)%330=3 ∧ L≤(s+330*j)^2 ∧ 8*(s+330*j)^2≤8*L+q := by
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
  let s := 330*(x/330+1)+3
  have hslo : x+1≤s := by dsimp [s]; omega
  have hshi : s≤x+333 := by dsimp [s]; omega
  refine ⟨s,?_⟩
  intro j hj
  change j≤r/200000 at hj
  have he : 200000*j≤r := by
    have h := (Nat.le_div_iff_mul_le (by decide : 0<200000)).1 hj
    omega
  have hlarge : 40*(s+330*j)≤40*x+r := by omega
  have hpow := Nat.pow_le_pow_left hlarge 2
  have hxmul := Nat.mul_le_mul_right r hxsmall
  have hrmul := Nat.mul_le_mul_right r (show 3≤r by omega)
  have hsmall : 8*(s+330*j)^2≤8*L+q := by nlinarith
  refine ⟨by dsimp [s]; omega, le_trans hxhi.le (Nat.pow_le_pow_left (by omega) 2), hsmall⟩

/-- Construct a nonempty progression in the full quarter for every e≥8. -/
theorem full_quarter_progression (e : ℕ) (he : 8≤e) :
    ∃ s k : ℕ, 8*11^e≤6*2^k ∧ 7*2^k≤20*11^e ∧
      ∀ j≤(11^e).sqrt/200000,
        (s+330*j)%330=3 ∧
        6*2^k≤4*(s+330*j)^2 ∧ 4*(s+330*j)^2<7*2^k ∧
        ¬ IsSquare (Yamamura.truncatedLog ((s+330*j)^2)).discr := by
  let q := 11^e
  have hq : 14641^2≤q := by
    change 11^8≤11^e
    exact Nat.pow_le_pow_right (by decide) he
  obtain ⟨L,k,hL,hl,hhi,hk,hqk⟩ := full_dyadic_cut q (by omega)
  obtain ⟨s,hs⟩ := progression_in_full_cut q L hq hhi
  refine ⟨s,k,by omega,hqk,?_⟩
  intro j hj
  obtain ⟨hm,hlo,hguard⟩ := hs j hj
  have hd1 : 6*2^k≤4*(s+330*j)^2 := by omega
  have hd2 : 4*(s+330*j)^2<7*2^k := by omega
  refine ⟨hm,hd1,hd2,?_⟩
  exact discr_nonsquare_two_three_four e (s+330*j) (by omega) (by omega) (by omega)
    (square_nine_of_root _ (Or.inl (by omega))) (by omega) (by omega)


private noncomputable def cubeFactor : (ZMod 11)[X] := polynomial [1,1,1]

private theorem cube_deg : cubeFactor.natDegree=2 :=
  polynomial_natDegree_of_head (a:=(1:ZMod 11)) (as:=[1,1]) one_ne_zero

private theorem cube_monic : cubeFactor.Monic := by
  exact polynomial_leadingCoeff_of_head (a:=(1:ZMod 11)) (as:=[1,1]) one_ne_zero

private theorem fifth_factor :
    monicBand 11 5 = (X-C 4)^2 * cubeFactor := by
  have h : times (times ([1,-4] : List (ZMod 11)) [1,-4]) [1,1,1] =
      1::bandTail 11 5 := by decide +kernel
  rw [← polynomial_band (p:=11) 5 (by decide) (by decide),← h,polynomial_times,
    polynomial_times, ← pow_two]
  simp [cubeFactor,polynomial,sub_eq_add_neg]

private theorem cube_geom_at (T : ℕ) (a b : List (ZMod 11))
    (h : listFast [1,1] T=(a,b)) :
    fast cubeFactor T = (polynomial a, polynomial b) := by
  have he := represent_fast ([1,1] : List (ZMod 11)) (by decide) T
  rw [h] at he
  exact he.symm

private theorem cube_three : fast cubeFactor 3 = (1,0) := by
  simpa [polynomial] using cube_geom_at 3 [1] [] (by decide +kernel)

private theorem cube_one : (fast cubeFactor 1).2=1 := by
  rw [cube_geom_at 1 [1,0] [1] (by decide +kernel)]
  simp [polynomial]

/-- The repeated linear factor contributes a square. The cube factor
is zero or one at square geometric exponents. -/
theorem small_five_eq (s : ℕ) (hs : 5≤s^2) :
    (monicBand 11 5).resultant (fast (monicBand 11 5) (s^2)).2 4 4 =
      ((geom (ZMod 11) (s^2-1)).eval 4)^2 * (if s%3=0 then 0 else 1) := by
  let n := s^2
  let d := n-1
  let H := monicBand 11 5
  let A : (ZMod 11)[X] := X-C 4
  let G := geom (ZMod 11) d
  have hn : d+1=n := by dsimp [d]; omega
  have hG : G.natDegree=d := geom_natDegree d
  obtain ⟨hm,hHd⟩ := monicBand_monic_degree (p:=11) (by decide : 0<5) (by decide)
  change H.Monic at hm
  change H.natDegree=4 at hHd
  have hle : H.natDegree≤G.natDegree := by rw [hHd,hG]; exact (by dsimp [d,n]; omega)
  have hred := resultant_modByMonic_small H G hm hle
  rw [hHd,hG] at hred
  have hfast := fast_geom_remainder H hm d
  rw [hn] at hfast
  change H.resultant (fast H n).2 4 4 = (G.eval 4)^2 * (if s%3=0 then 0 else 1)
  rw [hfast,← hred,show H=A^2*cubeFactor from fifth_factor]
  have ha : A.natDegree=1 := natDegree_X_sub_C _
  have hpowdeg : (A^2).natDegree=2 := by rw [natDegree_pow,ha]
  have hprod := resultant_mul_left (A^2) cubeFactor G d hG.le
  rw [hpowdeg,cube_deg] at hprod
  change _ = _ at hprod
  rw [hprod]
  have hA : A.leadingCoeff≠0 := by simp [A]
  have hpow := resultant_pow_left (f:=A) (g:=G) 2 d (pow_ne_zero 2 hA) hG.le
  rw [ha,hpowdeg] at hpow
  change (A^2).resultant G 2 d = (A.resultant G 1 d)^2 at hpow
  rw [hpow,show A.resultant G 1 d=G.eval 4 from
    resultant_X_sub_C_left _ _ _ hG.le]
  change _ * _ = _ * _
  congr 1
  have hc : cubeFactor.natDegree≤G.natDegree := by
    rw [cube_deg,hG]; dsimp [d,n]; omega
  have hr := resultant_modByMonic_small cubeFactor G cube_monic hc
  rw [cube_deg,hG] at hr
  rw [hr]
  have hh := fast_geom_remainder cubeFactor cube_monic d
  rw [hn] at hh
  rw [← hh,fast_snd_period_of_pair cubeFactor cube_monic 3
    (congrArg Prod.fst cube_three) (congrArg Prod.snd cube_three)]
  have hmod : n%3 = (s%3)*(s%3)%3 := by dsimp [n]; rw [pow_two,Nat.mul_mod]
  have hc1 : cubeFactor.coeff 2=1 := by rw [← cube_deg]; exact cube_monic.coeff_natDegree
  have vals : s%3=0 ∨ s%3=1 ∨ s%3=2 := by omega
  rcases vals with h0|h1|h2
  · rw [hmod,h0]
    simp [fast,resultant_zero_right]
  · rw [hmod,h1]
    change cubeFactor.resultant (fast cubeFactor 1).2 2 2=1
    rw [cube_one,resultant_one_right,hc1,one_pow]
  · rw [hmod,h2]
    change cubeFactor.resultant (fast cubeFactor 1).2 2 2=1
    rw [cube_one,resultant_one_right,hc1,one_pow]

/-- The fifth-band monic residue is square at every square exponent,
so nonzero unit tests in this band cannot settle those degrees. -/
theorem small_five_square (s : ℕ) (hs : 5≤s^2) :
    IsSquare ((monicBand 11 5).resultant (fast (monicBand 11 5) (s^2)).2 4 4) := by
  rw [small_five_eq s hs]
  split
  · simp
  · simp only [mul_one]
    exact ⟨_,pow_two _⟩

theorem normalized_five_square (e s : ℕ) (hs : 5≤s^2) (hband : s^2/11^e=5) :
    IsSquare ((↑(s^2) : ZMod 11) * bandResidue 11 e (s^2)) := by
  have h := bandResidue_eq (p:=11) e (s^2) (by omega) (by omega)
  dsimp only at h
  rw [hband] at h
  rw [h]
  apply IsSquare.mul _ (small_five_square s hs)
  rw [Nat.cast_pow]
  exact ⟨_,pow_two _⟩


/-- A fourth-band witness in the hard quarter, beyond the finite replay of
PR 347. Here the geometric exponent is 862773129. -/
theorem hard_example_four :
    6*2^29≤4*(29373:ℕ)^2 ∧ 4*(29373:ℕ)^2<7*2^29 ∧
      ¬IsSquare (Yamamura.truncatedLog (29373^2)).discr := by
  refine ⟨by decide,by decide,?_⟩
  exact discr_nonsquare_four 8 29373 (by decide) (by decide) (by decide)
    (by decide) (by decide)

end Yamamura.Research.ElevenFullQuarter
