module

public import Yamamura.Research.TranslatedSquareBlocks
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-! # A ramified prime test on the actual conductor product

The geometric factorization follows #291 (6196872b). We keep the fixed
integer normalization at both ends, including the change of denominator.
-/

@[expose] public noncomputable section
namespace Yamamura.Research.RamifiedSign

open Polynomial TruncatedLogConductorProduct TranslatedSquareBlocks OddSquare

def G (R : Type*) [CommRing R] (n : ℕ) : R[X] := ∑ i ∈ Finset.range n, X^i

def H (n : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range n, C ((bandLCM n/(i+1) : ℕ) : ℤ) * X^(i+1)

def norm (n : ℕ) : ℤ := (G ℤ n).resultant (H n) (n-1) n

theorem norm_sign {p e n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : 0 < e)
    (hn : Odd n) (hl : 2*p^e ≤ n) (hu : n < 3*p^e) :
    jacobiSym (norm n) p = jacobiSym (SeedPattern.seed n) p := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← full_sign hp hp5 he hn hl hu]
  have h0 : ((bandLCM n : ℕ) : ZMod p) = 0 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    exact (dvd_pow_self p he.ne').trans (dvd_bandLCM _ _ (pow_pos hp.pos _) (by omega))
  have hcast : (norm n : ZMod p) = (conductorProduct n : ZMod p) := by
    obtain ⟨t,ht⟩ := hn
    rw [ht] at h0 ⊢
    rw [full,norm,Nat.add_sub_cancel]
    let f := Int.castRingHom (ZMod p)
    change f ((bandGeom ℤ t).resultant (H _) _ _) = f _
    rw [← resultant_map_map, ← resultant_map_map,
      show bandIntegral (2*t+1) (bandLCM (2*t+1)) = C (bandLCM (2*t+1):ℤ)+H (2*t+1) from rfl,
      Polynomial.map_add, Polynomial.map_C]
    rw [show f (bandLCM (2*t+1):ℤ) = 0 by change (((bandLCM (2*t+1):ℕ):ℤ):ZMod p) = 0; rw [Int.cast_natCast,h0],C_0,zero_add]
  rw [← jacobiSym.legendreSym.to_jacobiSym, ← jacobiSym.legendreSym.to_jacobiSym]
  simp only [legendreSym,hcast]

private lemma scale {p d e : ℕ} [Fact p.Prime] (hd : 0 < d) (hp : d < p)
    (he : 0 < e) :
    ∃ c : ZMod p, c ≠ 0 ∧
      (bandIntegral (d*p^e) (bandLCM (d*p^e))).map (Int.castRingHom (ZMod p)) =
        C c * ((H d).map (Int.castRingHom (ZMod p)))^(p^e) := by
  have hp' : p.Prime := Fact.out
  let Q := p^e
  let D := bandLCM (d*Q)
  have hQ : 0 < Q := pow_pos hp'.pos _
  have hD : Q ∣ D := dvd_bandLCM _ _ hQ (Nat.le_mul_of_pos_left _ hd)
  have hmax : ¬ p^(e+1) ∣ D := by
    apply prime_pow_not_dvd_bandLCM hp' (by omega)
    rw [pow_succ,mul_comm _ p]
    exact Nat.mul_lt_mul_of_pos_right hp hQ
  have hdD : bandLCM d ∣ D / Q := by
    apply Finset.lcm_dvd_iff.mpr
    intro i hi
    rw [Nat.dvd_div_iff_mul_dvd hD,mul_comm]
    exact dvd_bandLCM _ _ (by positivity)
      (Nat.mul_le_mul_right Q (Finset.mem_range.mp hi))
  obtain ⟨w,hw⟩ := hdD
  have hDw : D = w * bandLCM d * Q := by rw [mul_comm w,← hw,Nat.div_mul_cancel hD]
  have hc : (w : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    rintro ⟨x,hx⟩
    apply hmax
    refine ⟨x*bandLCM d,?_⟩
    rw [hDw,hx,pow_succ]
    unfold Q; ring
  have hzero : (D:ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr ((dvd_pow_self p he.ne').trans hD)
  let i (a : ℕ) := (a+1)*Q-1
  have hi (a : ℕ) : i a + 1 = (a+1)*Q := Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) hQ)
  let S := (Finset.range d).image i
  have hS : S ⊆ Finset.range (d*Q) := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    have hh := Nat.mul_le_mul_right Q (show a+1 ≤ d from Finset.mem_range.mp ha)
    rw [← hi] at hh
    exact Finset.mem_range.mpr hh
  let f (b : ℕ) : (ZMod p)[X] := C ((D/(b+1) : ℕ) : ZMod p) * X^(b+1)
  have hsum : ∑ b ∈ S, f b = ∑ b ∈ Finset.range (d*Q), f b := by
    apply Finset.sum_subset hS
    intro b hb hn
    have hdiv : ¬ Q ∣ b+1 := by
      rintro ⟨a,ha⟩
      have ha' : 0 < a := by by_contra! h; rw [show a=0 by omega,mul_zero] at ha; omega
      rw [mul_comm] at ha
      have had := Nat.le_of_mul_le_mul_right
        (show a*Q ≤ d*Q by rw [←ha]; exact Finset.mem_range.mp hb) hQ
      exact hn (Finset.mem_image.mpr ⟨a-1,Finset.mem_range.mpr (by omega),by
        unfold i; rw [Nat.sub_add_cancel ha',←ha,Nat.add_sub_cancel]⟩)
    have hz : ((D/(b+1):ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr
      ((prime_dvd_quotient_iff_not_pow_dvd hp' hD hmax
        (dvd_bandLCM _ _ (by omega) (Finset.mem_range.mp hb))).mpr hdiv)
    unfold f; rw [hz,C_0,zero_mul]
  have hin : Function.Injective i := by
    intro x y hh
    have h := (hi x).symm.trans ((congrArg (·+1) hh).trans (hi y))
    have := Nat.eq_of_mul_eq_mul_right hQ h
    omega
  refine ⟨w,hc,?_⟩
  change (bandIntegral (d*Q) D).map _ = _
  simp only [bandIntegral,H,Polynomial.map_add,Polynomial.map_C,Polynomial.map_sum,
    Polynomial.map_mul,Polynomial.map_X,Polynomial.map_pow]
  simp only [map_natCast]
  change C (D:ZMod p) + (∑ b ∈ Finset.range (d*Q), f b) =
    C (w:ZMod p) * (∑ b ∈ Finset.range d, C ((bandLCM d/(b+1) : ℕ) : ZMod p) * X^(b+1))^(p^e)
  rw [hzero,C_0,zero_add,← hsum]
  unfold S
  rw [Finset.sum_image hin.injOn,sum_pow_char_pow p e,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  unfold f
  have hdv : a+1 ∣ bandLCM d := dvd_bandLCM _ _ (by omega) (Finset.mem_range.mp ha)
  rw [hi,hDw,Nat.mul_div_mul_right _ _ hQ,Nat.mul_div_assoc _ hdv,Nat.cast_mul,
    C_mul,mul_pow,←C_pow,ZMod.pow_card_pow,←pow_mul,mul_assoc]


private lemma geom_pow {p : ℕ} [Fact p.Prime] (d e : ℕ) :
    G (ZMod p) (d*p^e) = (X-C 1)^(p^e-1) * (G (ZMod p) d)^(p^e) := by
  have hq : 0 < p^e := pow_pos (Fact.out (p := Nat.Prime p)).pos _
  have hg (m : ℕ) : G (ZMod p) m * (X - C 1) = X^m-1 := by
    rw [C_1]; exact geom_sum_mul _ m
  apply mul_right_cancel₀ (X_sub_C_ne_zero 1)
  rw [hg, mul_right_comm,← pow_succ,Nat.sub_add_cancel hq,mul_comm _ ((G _ d)^(p^e)),
    ← mul_pow,hg,sub_pow_char_pow,←pow_mul,one_pow]

private lemma gdeg {d : ℕ} (hd : Odd d) {p : ℕ} [Fact p.Prime] :
    (G (ZMod p) d).natDegree = d-1 := by
  obtain ⟨t,rfl⟩ := hd
  rw [Nat.add_sub_cancel]
  exact bandGeom_natDegree _ _

private lemma drop {p d n : ℕ} [Fact p.Prime] (hd : Odd d)
    (f : (ZMod p)[X]) (hf : f.natDegree ≤ n) :
    (G (ZMod p) d).resultant f (d-1) n = (G (ZMod p) d).resultant f (d-1) f.natDegree := by
  have h : (G (ZMod p) d).Monic := monic_geom_sum_X (by have := Nat.odd_iff.mp hd; omega : d ≠ 0)
  have hc : (G (ZMod p) d).coeff (d-1) = 1 := by
    rw [← gdeg (p := p) hd]; exact h
  have he := resultant_add_right_deg (G (ZMod p) d) f (d-1) f.natDegree (n-f.natDegree) le_rfl
  rwa [Nat.add_sub_of_le hf,hc,one_pow,one_mul] at he

private lemma factor {p d : ℕ} [Fact p.Prime] (hd : Odd d)
    (e : ℕ) (h : (ZMod p)[X]) (hle : h.natDegree ≤ d) (h1 : h.eval 1 ≠ 0) :
    (G (ZMod p) (d*p^e)).resultant h (d*p^e-1) d =
      (G (ZMod p) d).resultant h (d-1) d := by
  have hq : 0 < p^e := pow_pos (Fact.out (p := Nat.Prime p)).pos _
  have hv : h.eval 1 ^ (p^e-1) = 1 := by
    apply mul_right_cancel₀ h1
    rw [←pow_succ,Nat.sub_add_cancel hq,ZMod.pow_card_pow,one_mul]
  have hg : (G (ZMod p) d).Monic := monic_geom_sum_X (by have := Nat.odd_iff.mp hd; omega : d ≠ 0)
  have hm := resultant_mul_left ((X - C (1:ZMod p))^(p^e-1)) ((G (ZMod p) d)^(p^e)) h d hle
  rw [← geom_pow, resultant_pow_left (G (ZMod p) d) _ _ _ (by rw [hg.leadingCoeff]; simp) hle,
    natDegree_pow,natDegree_X_sub_C,mul_one,resultant_X_sub_C_pow_left _ _ _ _ hle,
    hv,one_mul,natDegree_pow,gdeg hd,ZMod.pow_card_pow] at hm
  have he : p^e-1+p^e*(d-1) = d*p^e-1 := by
    rw [Nat.mul_sub,mul_one,mul_comm (p^e) d]
    have := Nat.le_mul_of_pos_left (p^e) (Nat.pos_of_ne_zero (by have := Nat.odd_iff.mp hd; omega : d ≠ 0))
    omega
  rwa [he] at hm

private lemma power_norm {p d : ℕ} [Fact p.Prime] (hp : Odd p) (hd : Odd d)
    (e : ℕ) (h : (ZMod p)[X]) (hle : h.natDegree ≤ d) (h1 : h.eval 1 ≠ 0) :
    (G (ZMod p) (d*p^e)).resultant (h^(p^e)) (d*p^e-1) (d*p^e) =
      (G (ZMod p) d).resultant h (d-1) d := by
  have hn : Odd (d*p^e) := hd.mul hp.pow
  have hne : h ≠ 0 := fun he ↦ h1 (by rw [he,eval_zero])
  have hL : (h^(p^e)).natDegree ≤ d*p^e := by
    rw [natDegree_pow,mul_comm d]
    exact Nat.mul_le_mul_left _ hle
  rw [drop hn _ hL, resultant_pow_right _ _ _ _ (gdeg hn).le
      (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hne)),
    ← drop hn _ hle,ZMod.pow_card_pow,factor hd e h hle h1]


theorem value_pos {d : ℕ} (hd : 0 < d) : 0 < (H d).eval 1 := by
  have hl : 0 < bandLCM d := Nat.pos_of_ne_zero
    (show bandLCM d ≠ 0 from ClearedTruncatedLog.denominator_ne_zero d)
  simp only [H,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one]
  exact Finset.sum_pos (fun i h ↦ by
    exact_mod_cast Nat.div_pos (Nat.le_of_dvd hl (dvd_bandLCM _ _ (Nat.succ_pos _)
      (Finset.mem_range.mp h))) (Nat.succ_pos i))
    ⟨0,Finset.mem_range.mpr hd⟩

private lemma reduced {p d e : ℕ} [Fact p.Prime] (hop : Odd p) (hd : Odd d) (hp : d < p)
    (he : 0 < e) (h1 : (((H d).eval 1 : ℤ) : ZMod p) ≠ 0) :
    ∃ z : ZMod p, z ≠ 0 ∧ (conductorProduct (d*p^e) : ZMod p) =
      z^2 * (norm d : ZMod p) := by
  have hd' : 0 < d := by have := Nat.odd_iff.mp hd; omega
  obtain ⟨c,hc,hmap⟩ := scale hd' hp he
  obtain ⟨t,ht⟩ := hd.mul (show Odd (p^e) from hop.pow)
  let f := Int.castRingHom (ZMod p)
  let h := (H d).map f
  have hle : h.natDegree ≤ d := by
    unfold h H
    rw [Polynomial.map_sum]
    apply natDegree_sum_le_of_forall_le
    intro i hi
    rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X]
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; exact Finset.mem_range.mp hi)
  have hv : h.eval 1 ≠ 0 := by
    have hh := eval_map_apply (p := H d) f 1
    rw [map_one] at hh
    rw [show h.eval 1 = _ from hh]
    exact h1
  have ge (m : ℕ) : (G ℤ m).map f = G (ZMod p) m := by simp [G,Polynomial.map_sum]
  have hn : conductorProduct (d*p^e) =
      (G ℤ (d*p^e)).resultant (bandIntegral (d*p^e) (bandLCM (d*p^e))) (d*p^e-1) (d*p^e) := by
    rw [ht,Nat.add_sub_cancel,full]; rfl
  refine ⟨c^t,pow_ne_zero _ hc,?_⟩
  rw [hn,norm]
  change f (resultant _ _ _ _) = _ * f (resultant _ _ _ _)
  rw [←resultant_map_map,←resultant_map_map,ge,ge]
  change (G (ZMod p) (d*p^e)).resultant ((bandIntegral _ _).map
    (Int.castRingHom (ZMod p))) _ _ = _ * (G (ZMod p) d).resultant h _ _
  rw [hmap,resultant_C_mul_right,power_norm hop hd e h hle hv,
    show d*p^e-1 = t*2 by omega,pow_mul]

/-- Exact sign at a divisor p of the degree, including a possible zero
of the harmonic norm. Only the value at 1 must be a unit. -/
theorem ramified_sign {p d e : ℕ} (hp : p.Prime) (hop : Odd p) (hd : Odd d)
    (hlt : d < p) (he : 0 < e) (h1 : (((H d).eval 1 : ℤ) : ZMod p) ≠ 0) :
    jacobiSym (conductorProduct (d*p^e)) p = jacobiSym (norm d) p := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨z,hz,heq⟩ := reduced hop hd hlt he h1
  rw [← jacobiSym.legendreSym.to_jacobiSym,← jacobiSym.legendreSym.to_jacobiSym]
  simp only [legendreSym,heq,map_mul,map_pow,quadraticChar_sq_one hz,one_mul]

/-- The ramified test works even if no second-band prime detects this root. -/
theorem symmetric {p u : ℕ} (hp : p.Prime) (hop : Odd p) (hu : Odd u) (hl : 3 ≤ u)
    (hlt : u^2 < p) (h1 : (((H (u^2)).eval 1 : ℤ) : ZMod p) ≠ 0)
    (hs : jacobiSym (norm (u^2)) p = -1) (v : ℕ) (hv : 0 < v) :
    ¬ IsSquare (truncatedLog ((u*p^v)^2)).discr ∧
    Nonempty ((truncatedLog ((u*p^v)^2)).Gal ≃* Equiv.Perm (Fin ((u*p^v)^2))) := by
  have h : jacobiSym (conductorProduct ((u*p^v)^2)) p = -1 := by
    rw [mul_pow,←pow_mul,ramified_sign hp hop hu.pow hlt (by omega) h1,hs]
  have hn : ¬ IsSquare (truncatedLog ((u*p^v)^2)).discr := by
    intro hsq
    apply ZMod.nonsquare_of_jacobiSym_eq_neg_one h
    apply IsSquare.map (Int.castRingHom (ZMod p))
    apply Rat.isSquare_intCast_iff.mp
    exact conductorProduct_isSquare_of_discr_isSquare (pow_two _) (hu.mul hop.pow) hsq
  exact ⟨hn,(galois_iff (hl.trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)))).mpr hn⟩

end Yamamura.Research.RamifiedSign
