module
public import Yamamura.Research.BandResultantIntegration
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic

@[expose] public section

open Polynomial

namespace Yamamura.Research.NearFourthThirdBand
open BandResultantCompression

/-- Trace of the (k)-th power of either scaled root, added together. -/
def traceSeq : ℕ → ℤ
  | 0 => 2
  | 1 => -3
  | k + 2 => -3 * traceSeq (k+1) - 12 * traceSeq k

section Field
variable {K : Type*} [Field K]

private theorem traceSeq_spec (a b : K) (hs : 2*(a+b)= -3) (hm : a*b=3) (k : ℕ) :
    (traceSeq k : K) = (2*a)^k+(2*b)^k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [traceSeq]; ring
  | one => simp only [traceSeq, Int.cast_neg, Int.cast_ofNat, pow_one]
           linear_combination -hs
  | more k h0 h1 =>
    have qa : (2*a)^2 + 3*(2*a)+12 = 0 := by
      linear_combination 2*a*hs - 4*hm
    have qb : (2*b)^2 + 3*(2*b)+12 = 0 := by
      linear_combination 2*b*hs - 4*hm
    simp only [traceSeq, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, h0, h1]
    rw [pow_add (2*a) k 2, pow_add (2*b) k 2, pow_succ (2*a) k, pow_succ (2*b) k]
    linear_combination -(2*a)^k*qa - (2*b)^k*qb

private theorem frobenius_pair {p : ℕ} [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
    (hp : p%2=1) (h2 : (2 : K) ≠ 0) (a b : K)
    (hs : a+b=-(3/2)) (hm : a*b=3) :
    let t := algebraMap (ZMod p) K (((-39 : ZMod p)/4)^(p/2))
    a^p = ((a+b)+t*(a-b))/2 ∧ b^p = ((a+b)-t*(a-b))/2 := by
  dsimp only
  let f := algebraMap (ZMod p) K
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2*2 by ring]; exact mul_ne_zero h2 h2
  have hd : (a-b)^2 = f ((-39 : ZMod p)/4) := by
    simp only [map_div₀, map_neg, map_ofNat]
    apply (eq_div_iff h4).2
    have hss : 2*(a+b) = (-3 : K) := by
      rw [mul_comm, hs, ← neg_div, div_mul_cancel₀ _ h2]
    have hsq := congrArg (fun x : K => x^2) hss
    linear_combination hsq-16*hm
  have hdiff : (a-b)^p = f (((-39 : ZMod p)/4)^(p/2))*(a-b) := by
    conv_lhs => rw [show p=2*(p/2)+1 by omega, pow_succ, pow_mul, hd]
    rw [map_pow]
  have hsp : (a+b)^p = a+b := by
    rw [hs]
    have h : (-(3/2 : K)) = f (-(3/2 : ZMod p)) := by simp only [map_neg, map_div₀, map_ofNat]
    rw [h, ← map_pow, ZMod.pow_card]
  rw [add_pow_char _ _ p] at hsp
  rw [sub_pow_char (p := p) _ _] at hdiff
  constructor
  · apply (eq_div_iff h2).2
    linear_combination hsp + hdiff
  · apply (eq_div_iff h2).2
    linear_combination hsp - hdiff


private theorem geom_eval_mul (x : K) (d : ℕ) :
    (geom K d).eval x * (x-1) = x^(d+1)-1 := by
  simpa only [geom, eval_finsetSum, eval_pow, eval_X] using geom_sum_mul x (d+1)

private theorem scaled_pair (a b c : K) (hs : a+b= -(3/2)) (hm : a*b=3)
    (h2 : (2 : K) ≠ 0) (d k : ℕ)
    (ha : a^(d+1)*a^k=c) (hb : b^(d+1)*b^k=c) :
    (geom K d).eval a * (geom K d).eval b * (11/2) * 6^k =
      6^k + c^2*2^k - c*(traceSeq k : K) := by
  have hs' : 2*(a+b) = -3 := by rw [mul_comm, hs, ← neg_div, div_mul_cancel₀ _ h2]
  have hden : (a-1)*(b-1) = (11/2 : K) := by
    apply (eq_div_iff h2).2
    linear_combination 2*hm-hs'
  have hprod : a^k*b^k=(3 : K)^k := by rw [← mul_pow, hm]
  have hscale : (6 : K)^k = 2^k*3^k := by rw [show (6 : K)=2*3 by ring, mul_pow]
  calc
    _ = (((geom K d).eval a * (a-1))*a^k) *
          (((geom K d).eval b * (b-1))*b^k)*2^k := by
      rw [← hden, hscale, ← hprod]
      ring
    _ = (c-a^k)*(c-b^k)*2^k := by
      have ea : (a^(d+1)-1)*a^k=c-a^k := by rw [sub_mul,ha,one_mul]
      have eb : (b^(d+1)-1)*b^k=c-b^k := by rw [sub_mul,hb,one_mul]
      rw [geom_eval_mul, geom_eval_mul, ea, eb]
    _ = _ := by
      rw [traceSeq_spec a b hs' hm, mul_pow, mul_pow, hscale, ← hprod]
      ring

private theorem split_powers {p d k : ℕ} {a b : K}
    (hm : a*b=3) (h3 : (3 : K) ≠ 0)
    (he : d+1+k+4=4*p) (ha : a^p=a) (hb : b^p=b) :
    a^(d+1)*a^k=1 ∧ b^(d+1)*b^k=1 := by
  have han : a ≠ 0 := by intro hz; apply h3; rw [← hm,hz,zero_mul]
  have hbn : b ≠ 0 := by intro hz; apply h3; rw [← hm,hz,mul_zero]
  have step (x : K) (hx : x ≠ 0) (hf : x^p=x) : x^(d+1)*x^k=1 := by
    apply mul_right_cancel₀ (pow_ne_zero 4 hx)
    rw [← pow_add, ← pow_add, he, Nat.mul_comm 4 p, pow_mul, hf, one_mul]
  exact ⟨step a han ha, step b hbn hb⟩

private theorem swap_powers {p d k : ℕ} {a b : K}
    (hm : a*b=3) (he : d+1+k=4*p+4) (ha : a^p=b) (hb : b^p=a) :
    a^(d+1)*a^k=(3 : K)^4 ∧ b^(d+1)*b^k=(3 : K)^4 := by
  constructor
  · rw [← pow_add, he, pow_add, Nat.mul_comm 4 p, pow_mul, ha, ← mul_pow, mul_comm b a, hm]
  · rw [← pow_add, he, pow_add, Nat.mul_comm 4 p, pow_mul, hb, ← mul_pow, hm]

private theorem split_one_power {p d : ℕ} {a b : K}
    (hm : a*b=3) (h3 : (3 : K) ≠ 0)
    (hs : a+b= -(3/2)) (h2 : (2 : K) ≠ 0) (h11 : (11 : K) ≠ 0)
    (he : d+1+3=4*p) (ha : a^p=a) (hb : b^p=b) :
    (geom K d).eval a * (geom K d).eval b = 1 := by
  have han : a ≠ 0 := by intro hz; apply h3; rw [← hm,hz,zero_mul]
  have hbn : b ≠ 0 := by intro hz; apply h3; rw [← hm,hz,mul_zero]
  have step (x : K) (hx : x ≠ 0) (hf : x^p=x) : x^(d+1)=x := by
    apply mul_right_cancel₀ (pow_ne_zero 3 hx)
    rw [← pow_add, he, Nat.mul_comm 4 p, pow_mul, hf, ← pow_succ']
  have hs' : 2*(a+b) = -3 := by rw [mul_comm,hs,← neg_div,div_mul_cancel₀ _ h2]
  have hden : (a-1)*(b-1) = (11/2 : K) := by
    apply (eq_div_iff h2).2
    linear_combination 2*hm-hs'
  apply mul_right_cancel₀ (show (a-1)*(b-1) ≠ 0 by rw [hden]; exact div_ne_zero h11 h2)
  calc
    _ = ((geom K d).eval a * (a-1))*((geom K d).eval b * (b-1)) := by ring
    _ = _ := by rw [geom_eval_mul, geom_eval_mul, step a han ha, step b hbn hb, one_mul]

end Field

section Base
variable {p : ℕ} [Fact p.Prime]

private theorem monicBand_three (h : 3<p) :
    monicBand p 3 = X^2 + C (3/2) * X + C 3 := by
  have h3 : (3 : ZMod p) ≠ 0 := nonzero_natCast_of_lt (by decide : 0 < 3) h
  unfold monicBand
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one]
  simp only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_one,inv_one,map_one,pow_zero,pow_one,mul_one]
  simp only [mul_add, mul_one, ← mul_assoc, ← C_mul, mul_inv_cancel₀ h3, C_1, one_mul, div_eq_mul_inv]
  ring

private theorem geom_map {K : Type*} [Field K] (f : ZMod p →+* K) (d : ℕ) :
    (geom (ZMod p) d).map f = geom K d := by
  simp [geom, Polynomial.map_sum]

private theorem pair_in_closure (hp : 3<p) (d : ℕ) :
    let K := AlgebraicClosure (ZMod p)
    ∃ a b : K, a+b= -(3/2) ∧ a*b=3 ∧
      algebraMap (ZMod p) K ((monicBand p 3).resultant (geom (ZMod p) d) 2 d)
        = (geom K d).eval a * (geom K d).eval b := by
  dsimp only
  let K := AlgebraicClosure (ZMod p)
  let f := algebraMap (ZMod p) K
  let H := (monicBand p 3).map f
  have hHd : H.natDegree = 2 := by
    rw [Polynomial.natDegree_map_eq_of_injective f.injective,
      (monicBand_monic_degree (by decide : 0<3) hp).2]
  have hH : H = X^2 + C (3/2) * X + C 3 := by
    unfold H
    rw [monicBand_three hp]
    simp only [Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_mul, map_C,
      map_div₀, map_ofNat, Polynomial.map_ofNat]
  obtain ⟨a,ha⟩ : ∃ x : K, IsRoot H x :=
    IsAlgClosed.exists_root H
      (ne_of_gt (natDegree_pos_iff_degree_pos.mp (by omega : 0 < H.natDegree)))
  let b : K := -(3/2)-a
  have hqa : a^2 + 3/2*a+3 = 0 := by
    simpa only [hH, IsRoot, eval_add, eval_pow, eval_X, eval_mul, eval_C] using ha
  have hs : a+b= -(3/2) := by dsimp [b]; ring
  have hm : a*b=3 := by dsimp [b]; linear_combination -hqa
  refine ⟨a,b,hs,hm,?_⟩
  have hfac : H = (X-C a)*(X-C b) := by
    rw [hH]
    have Hs := congrArg C hs
    have Hm := congrArg C hm
    rw [map_add, map_neg] at Hs
    rw [map_mul] at Hm
    linear_combination Hs * X - Hm
  change f ((monicBand p 3).resultant (geom (ZMod p) d) 2 d) = _
  rw [← resultant_map_map, geom_map, show (monicBand p 3).map f = H from rfl, hfac]
  have hgd := (geom_natDegree (K := K) d).le
  have hprod := resultant_mul_left (X-C a) (X-C b) (geom K d) d hgd
  simpa only [natDegree_X_sub_C, Nat.reduceAdd, resultant_X_sub_C_left _ _ _ hgd] using hprod

private theorem halfPow_div4 (hp : p%2=1) (h2 : (2 : ZMod p) ≠ 0) :
    ((-39 : ZMod p)/4)^(p/2) = (legendreSym p (-39) : ZMod p) := by
  rw [legendreSym.eq_pow, Int.cast_neg, Int.cast_ofNat, div_pow]
  have hh : (4 : ZMod p)^(p/2)=1 := by
    rw [show (4 : ZMod p) = 2^2 by ring, ← pow_mul]
    apply mul_right_cancel₀ h2
    rw [← pow_succ, show 2*(p/2)+1=p by omega, ZMod.pow_card, one_mul]
  rw [hh,div_one]

private theorem baseFacts (hp : 3<p) (hodd : p%2=1) (d : ℕ) :
    let K := AlgebraicClosure (ZMod p)
    let f := algebraMap (ZMod p) K
    ∃ a b : K, (2 : K) ≠ 0 ∧ (3 : K) ≠ 0 ∧
      a+b= -(3/2) ∧ a*b=3 ∧
      f ((monicBand p 3).resultant (geom (ZMod p) d) 2 d)
        = (geom K d).eval a * (geom K d).eval b ∧
      (legendreSym p (-39)=1 → a^p=a ∧ b^p=b) ∧
      (legendreSym p (-39)= -1 → a^p=b ∧ b^p=a) := by
  dsimp only
  let K := AlgebraicClosure (ZMod p)
  let f := algebraMap (ZMod p) K
  have : CharP K p := charP_of_injective_algebraMap f.injective p
  have h2z : (2 : ZMod p) ≠ 0 := nonzero_natCast_of_lt (p := p) (by decide : 0<2) (lt_trans (by decide : 2<3) hp)
  have h3z : (3 : ZMod p) ≠ 0 := nonzero_natCast_of_lt (by decide : 0<3) hp
  have h2 : (2 : K) ≠ 0 := by simpa only [map_ofNat] using (_root_.map_ne_zero f).2 h2z
  have h3 : (3 : K) ≠ 0 := by simpa only [map_ofNat] using (_root_.map_ne_zero f).2 h3z
  obtain ⟨a,b,hs,hm,hr⟩ := pair_in_closure hp d
  refine ⟨a,b,h2,h3,hs,hm,hr,?_⟩
  have ⟨ha,hb⟩ := frobenius_pair hodd h2 a b hs hm
  rw [halfPow_div4 hodd h2z] at ha hb
  constructor
  · intro h
    rw [h,Int.cast_one,map_one] at ha hb
    rw [eq_div_iff h2] at ha hb
    constructor <;> apply mul_right_cancel₀ h2 <;> first | linear_combination ha | linear_combination hb
  · intro h
    rw [h,Int.cast_neg,Int.cast_one,map_neg,map_one] at ha hb
    rw [eq_div_iff h2] at ha hb
    constructor <;> apply mul_right_cancel₀ h2 <;> first | linear_combination ha | linear_combination hb


/-- The true monic third-band critical residue; the left operand has degree two. -/
noncomputable def thirdBandResidue (p d : ℕ) : ZMod p :=
  (monicBand p 3).resultant (geom (ZMod p) d) 2 d

/-- Frobenius-fixed roots, with offset `k+4`.  No geometric value is inverted;
the identity also holds when the resultant vanishes. -/
theorem thirdBand_scaled_split (hp : 3<p) (hodd : p%2=1)
    (d k : ℕ) (he : d+1+k+4=4*p) (hf : legendreSym p (-39)=1) :
    thirdBandResidue p d * (11/2) * 6^k =
      6^k + 2^k - (traceSeq k : ZMod p) := by
  obtain ⟨a,b,h2,h3,hs,hm,hr,hfix,_⟩ := baseFacts hp hodd d
  obtain ⟨ha,hb⟩ := hfix hf
  obtain ⟨ea,eb⟩ := split_powers hm h3 he ha hb
  apply (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
  simpa only [thirdBandResidue, map_mul, map_div₀, map_ofNat, map_pow, map_add, map_sub,
      map_intCast, hr, one_pow, one_mul] using scaled_pair a b 1 hs hm h2 d k ea eb

/-- Frobenius-swapped roots, with offset `k-4`. -/
theorem thirdBand_scaled_swap (hp : 3<p) (hodd : p%2=1)
    (d k : ℕ) (he : d+1+k=4*p+4) (hf : legendreSym p (-39)= -1) :
    thirdBandResidue p d * (11/2) * 6^k =
      6^k + 3^8*2^k - 3^4*(traceSeq k : ZMod p) := by
  obtain ⟨a,b,h2,_,hs,hm,hr,_,hswap⟩ := baseFacts hp hodd d
  obtain ⟨ha,hb⟩ := hswap hf
  obtain ⟨ea,eb⟩ := swap_powers hm he ha hb
  apply (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
  simpa only [thirdBandResidue, map_mul, map_div₀, map_ofNat, map_pow, map_add, map_sub,
      map_intCast, hr, ← pow_mul, Nat.reduceMul] using
    scaled_pair a b (3^4) hs hm h2 d k ea eb

/-- Offset three yields a trivial residue precisely in the fixed-root case;
this lemma asserts the fixed-root direction only. -/
theorem thirdBand_split_offset_three (hp : 3<p) (hodd : p%2=1)
    (h11 : (11 : ZMod p) ≠ 0)
    (d : ℕ) (he : d+1+3=4*p) (hf : legendreSym p (-39)=1) :
    thirdBandResidue p d = 1 := by
  obtain ⟨a,b,h2,h3,hs,hm,hr,hfix,_⟩ := baseFacts hp hodd d
  obtain ⟨ha,hb⟩ := hfix hf
  let f := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  have h11K : (11 : AlgebraicClosure (ZMod p)) ≠ 0 := by
    simpa only [map_ofNat] using (_root_.map_ne_zero f).2 h11
  apply f.injective
  rw [map_one, thirdBandResidue, hr]
  exact split_one_power hm h3 hs h2 h11K he ha hb

private theorem residue_to_small (hp : 3<p) (n : ℕ) (hn : 3≤n) :
    (monicBand p 3).resultant (fast (monicBand p 3) n).2 2 2 =
      thirdBandResidue p (n-1) := by
  obtain ⟨hmon, hd⟩ := monicBand_monic_degree (by decide : 0<3) hp
  have hle : (monicBand p 3).natDegree ≤ (geom (ZMod p) (n-1)).natDegree := by
    rw [hd,geom_natDegree]; omega
  have h := resultant_modByMonic_small _ _ hmon hle
  rw [hd,geom_natDegree] at h
  rw [thirdBandResidue,h,← fast_geom_remainder _ hmon,Nat.sub_add_cancel (show 1≤n by omega)]

/-- Transfer to the actual rational discriminant, not an auxiliary norm.
The square-check on the reduced residue includes the exact global scale. -/
theorem discr_nonsquare_of_thirdBandResidue (hp : p.Prime) (hp3 : 3<p)
    (n : ℕ) (hlo : 3*p≤n) (hhi : n<4*p) (hpow : n<p^2) (hmod : n%4=1)
    (hw : ¬ IsSquare ((n : ZMod p) * thirdBandResidue p (n-1))) :
    ¬ IsSquare (Yamamura.truncatedLog n).discr := by
  apply discr_not_square_of_band_small (p:=p) (e:=1) hp (by decide)
  · simpa using (show p≤n by omega)
  · exact hpow
  · exact hmod
  · dsimp only
    have hm : n/p^1=3 := by
      rw [pow_one]
      apply Nat.le_antisymm
      · have hdiv : n/p < 4 := (Nat.div_lt_iff_lt_mul hp.pos).2 (by omega)
        omega
      · exact (Nat.le_div_iff_mul_le hp.pos).2 hlo
    rw [hm, residue_to_small hp3 n (by omega)]
    exact hw


private theorem odd_scale_square (x B : ZMod p) (h2 : (2 : ZMod p) ≠ 0)
    (k : ℕ) (hk : k%2=1) (h : x*(11/2)*6^k=B) :
    IsSquare x → IsSquare (33*B) := by
  have hs : (33 : ZMod p)*B = x*(33*6^(k/2))^2 := by
    rw [← h]
    have hz : (6 : ZMod p)^k = (6^(k/2))^2 * 6 := by
      conv_lhs => rw [show k=(k/2)*2+1 by omega, pow_succ, pow_mul]
    rw [hz]
    field_simp
    ring
  rw [hs]
  exact fun hx => hx.mul ⟨_, pow_two _⟩

private theorem odd_square_scale (s : ℕ) (hs : s%2=1) :
    s^2%4=1 := by
  have h : s=2*(s/2)+1 := by omega
  conv_lhs => rw [h]
  rw [show (2*(s/2)+1)^2=4*((s/2)^2+s/2)+1 by ring]
  omega

private theorem nonsquare_of_scaled (hp : p.Prime) (hp3 : 3<p) (s k : ℕ)
    (hs : s%2=1) (hlo : 3*p≤s^2) (hhi : s^2<4*p) (hpow : s^2<p^2) (hk : k%2=1)
    (B : ZMod p) (h : thirdBandResidue p (s^2-1)*(11/2)*6^k=B)
    (hw : ¬ IsSquare (33*B)) : ¬ IsSquare (Yamamura.truncatedLog (s^2)).discr := by
  apply discr_nonsquare_of_thirdBandResidue hp hp3 (s^2) hlo hhi hpow (odd_square_scale s hs)
  intro hn
  have hsn : (s : ZMod p) ≠ 0 := by
    apply nonzero_natCast_of_lt <;> nlinarith
  apply hw
  apply odd_scale_square _ _ (nonzero_natCast_of_lt (p := p) (by decide : 0<2)
    (lt_trans (by decide : 2<3) hp3)) k hk h
  obtain ⟨u, hu⟩ := hn
  refine ⟨u/(s : ZMod p), ?_⟩
  rw [Nat.cast_pow] at hu
  field_simp
  linear_combination hu

/-- The signed-offset formula yields a checked discriminant witness when the
Frobenius fixes the two roots and the scaled trace numerator is nonsquare. -/
theorem discr_nonsquare_split (hp : p.Prime) (hp3 : 3<p) (s k : ℕ) (hs : s%2=1)
    (hlo : 3*p≤s^2) (hhi : s^2<4*p) (hpow : s^2<p^2) (hk : k%2=1)
    (he : s^2+k+4=4*p) (hf : legendreSym p (-39)=1)
    (hw : ¬ IsSquare (33*(6^k+2^k-(traceSeq k : ZMod p)))) :
    ¬ IsSquare (Yamamura.truncatedLog (s^2)).discr := by
  have hn : s^2-1+1=s^2 := by omega
  have hpodd : p%2=1 := (Nat.odd_iff.mp (hp.odd_of_ne_two (by omega)))
  exact nonsquare_of_scaled hp hp3 s k hs hlo hhi hpow hk _
    (thirdBand_scaled_split hp3 hpodd (s^2-1) k (by rwa [hn]) hf) hw

/-- The analogous checked criterion for the Frobenius-swapped roots. -/
theorem discr_nonsquare_swap (hp : p.Prime) (hp3 : 3<p) (s k : ℕ) (hs : s%2=1)
    (hlo : 3*p≤s^2) (hhi : s^2<4*p) (hpow : s^2<p^2) (hk : k%2=1)
    (he : s^2+k=4*p+4) (hf : legendreSym p (-39)= -1)
    (hw : ¬ IsSquare (33*(6^k+3^8*2^k-3^4*(traceSeq k : ZMod p)))) :
    ¬ IsSquare (Yamamura.truncatedLog (s^2)).discr := by
  have hn : s^2-1+1=s^2 := by omega
  have hpodd : p%2=1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  exact nonsquare_of_scaled hp hp3 s k hs hlo hhi hpow hk _
    (thirdBand_scaled_swap hp3 hpodd (s^2-1) k (by rwa [hn]) hf) hw


/-- In the swapped-root branch, zero residue forces an exact common period of
the conjugate roots. Both geometric evaluations vanish, not just one. -/
private theorem swap_zero_roots (hp : 3<p) (hodd : p%2=1) (d : ℕ)
    (hf : legendreSym p (-39)= -1) (hz : thirdBandResidue p d = 0) :
    let K := AlgebraicClosure (ZMod p)
    ∃ a b : K, a*b=3 ∧ a≠b ∧ a^p=b ∧ b^p=a ∧ a^(d+1)=1 ∧ b^(d+1)=1 := by
  obtain ⟨a,b,h2,_,hs,hm,hr,_,hswap⟩ := baseFacts hp hodd d
  obtain ⟨ha,hb⟩ := hswap hf
  have hne : a≠b := by
    intro he
    have hs' : 2*(a+b)= -3 := by rw [mul_comm,hs,← neg_div,div_mul_cancel₀ _ h2]
    have hsq := congrArg (fun x : AlgebraicClosure (ZMod p) => x^2) hs'
    have hδ : 4*(a-b)^2 = -39 := by linear_combination hsq - 16*hm
    rw [he,sub_self,zero_pow (by decide),mul_zero] at hδ
    let f := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
    have h0 : (-39 : ZMod p) = 0 := by
      apply f.injective
      simpa only [map_neg,map_ofNat,map_zero] using hδ.symm
    have h1 : ((-39 : ℤ) : ZMod p) = 0 := by simpa only [Int.cast_neg,Int.cast_ofNat] using h0
    have hh := (legendreSym.eq_zero_iff p (-39)).2 h1
    rw [hf] at hh
    contradiction
  rw [← thirdBandResidue, hz, map_zero] at hr
  have hstep (x : AlgebraicClosure (ZMod p)) (hx : (geom _ d).eval x=0) : x^(d+1)=1 := by
    have h := geom_eval_mul x d
    rw [hx,zero_mul,eq_comm,sub_eq_zero] at h
    exact h
  rcases mul_eq_zero.mp hr.symm with hza | hzb
  · have ea := hstep a hza
    have eb : b^(d+1)=1 := by rw [← ha, ← pow_mul, Nat.mul_comm, pow_mul, ea, one_pow]
    exact ⟨a,b,hm,hne,ha,hb,ea,eb⟩
  · have eb := hstep b hzb
    have ea : a^(d+1)=1 := by rw [← hb, ← pow_mul, Nat.mul_comm, pow_mul, eb, one_pow]
    exact ⟨a,b,hm,hne,ha,hb,ea,eb⟩

/-- Coprimality with p+1 rules out the singular residue in the swapped-root
case. The ratio of the roots has nontrivial order dividing both p+1 and
the full geometric exponent if the resultant vanishes. -/
theorem thirdBand_swap_ne_zero_of_coprime (hp : 3<p) (hodd : p%2=1) (d : ℕ)
    (hf : legendreSym p (-39)= -1) (hc : (d+1).Coprime (p+1)) :
    thirdBandResidue p d ≠ 0 := by
  intro hz
  obtain ⟨a,b,_,hne,ha,hb,ea,eb⟩ := swap_zero_roots hp hodd d hf hz
  have ha0 : a ≠ 0 := by intro h; simp [h] at ea
  have hb0 : b ≠ 0 := by intro h; simp [h] at eb
  have hratio : (a/b)^(d+1)=1 := by rw [div_pow,ea,eb,div_one]
  have hnorm : (a/b)^(p+1)=1 := by
    rw [pow_succ,div_pow,ha,hb,div_mul_div_comm,mul_comm b a,div_self (mul_ne_zero ha0 hb0)]
  have heq := (pow_eq_one_iff_of_coprime hc).1 ⟨hratio,hnorm⟩
  exact hne (by rwa [div_eq_iff hb0, one_mul] at heq)

/-- If three is a nonsquare, the swapped-root residue cannot vanish at an
odd geometric exponent: otherwise three itself would have odd order. -/
theorem thirdBand_swap_ne_zero_of_three (hp : 3<p) (hodd : p%2=1) (d : ℕ)
    (hf : legendreSym p (-39)= -1) (hd : d%2=0) (h3 : legendreSym p 3= -1) :
    thirdBandResidue p d ≠ 0 := by
  intro hz
  obtain ⟨a,b,hm,_,_,_,ea,eb⟩ := swap_zero_roots hp hodd d hf hz
  have hone : (3 : ZMod p)^(d+1)=1 := by
    apply (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
    rw [map_pow,map_ofNat,map_one,← hm,mul_pow,ea,eb,one_mul]
  apply (legendreSym.eq_neg_one_iff p).mp h3
  refine ⟨(3 : ZMod p)^(d/2+1),?_⟩
  rw [Int.cast_ofNat]
  rw [← pow_add,show d/2+1+(d/2+1)=d+1+1 by omega,pow_succ,hone,one_mul]

/-- At offset three the swapped-root criterion reduces to the fixed integer
5599. Thus modular proof checking need not compute any variable trace. -/
theorem discr_nonsquare_swap_offset_three (hp : p.Prime) (hp3 : 3<p) (s : ℕ)
    (hs : s%2=1) (hlo : 3*p≤s^2) (hpow : s^2<p^2) (he : s^2+3=4*p)
    (hf : legendreSym p (-39)= -1) (hw : legendreSym p 5599= -1) :
    ¬ IsSquare (Yamamura.truncatedLog (s^2)).discr := by
  apply discr_nonsquare_swap hp hp3 s 7 hs hlo (by omega) hpow (by decide) (by omega) hf
  have hcalc : (33 : ℤ)*(6^7+3^8*2^7-3^4*traceSeq 7) = (5599 : ℤ)*(3^4)^2 := by decide
  have hcalc' := congrArg (Int.castRingHom (ZMod p)) hcalc
  simp only [map_mul,map_sub,map_add,map_pow,Int.coe_castRingHom,Int.cast_ofNat] at hcalc'
  rw [hcalc']
  intro ht
  obtain ⟨x,hx⟩ := ht
  have h3 : (3 : ZMod p) ≠ 0 := nonzero_natCast_of_lt (by decide : 0<3) hp3
  have h3p : (3 : ZMod p)^4 ≠ 0 := pow_ne_zero _ h3
  apply (legendreSym.eq_neg_one_iff p).mp hw
  refine ⟨x/3^4,?_⟩
  rw [Int.cast_ofNat]
  field_simp
  linear_combination hx

end Base
end Yamamura.Research.NearFourthThirdBand
