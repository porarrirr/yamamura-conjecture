module

public import Yamamura.Research.SeedPattern
public import Yamamura.Research.DyadicBandPlacement
public import Yamamura.Research.OddSquareCriterion
public import Yamamura.Research.TruncatedLogConductorProduct
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Prescribing a whole word of full conductor signs in the third quarter -/

@[expose] public section
namespace Yamamura.Research.TranslatedSquareBlocks

open Polynomial ClearedTruncatedLog TruncatedLogConductorProduct OddSquare SeedPattern

private lemma full (t : ℕ) : conductorProduct (2*t+1) =
    (bandGeom ℤ t).resultant (bandIntegral (2*t+1) (bandLCM (2*t+1))) (2*t) (2*t+1) := by
  let n := 2*t+1
  have hn : 0 < n := Nat.succ_pos _
  have hs : ∏ d ∈ n.divisors.erase 1, (cyclotomic d ℤ).leadingCoeff ≠ 0 := by
    simp [(cyclotomic.monic _ ℤ).leadingCoeff]
  have hdeg : (integralPoly n (denominator n)).natDegree = n := by
    have hd : (denominator n : ℚ) ≠ 0 := by exact_mod_cast denominator_ne_zero n
    rw [← natDegree_map_eq_of_injective (f := algebraMap ℤ ℚ) (Int.cast_injective (α := ℚ)),
      map_leastCommonMultiple, natDegree_C_mul hd, natDegree_truncatedLog]
  have h := resultant_prod_left _ _ (integralPoly n (denominator n)) n hs hdeg.le
  rw [prod_cyclotomic_eq_geom_sum hn ℤ] at h
  change (bandGeom ℤ t).resultant _ (bandGeom ℤ t).natDegree _ = _ at h
  rw [bandGeom_natDegree] at h
  unfold conductorProduct
  simp_rw [show (integralPoly (2*t+1) (denominator (2*t+1))).natDegree = 2*t+1 from hdeg]
  exact h.symm

/-- The equality includes a possible zero. It requires no coprimality
between p and the degree and uses the entire fixed integral product. -/
theorem full_sign {n p e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : 0 < e)
    (hn : Odd n) (hl : 2*p^e ≤ n) (hu : n < 3*p^e) :
    jacobiSym (conductorProduct n) p = jacobiSym (seed n) p := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨t,ht⟩ := hn
  rw [ht] at hl hu ⊢
  have h3 : (3 : ZMod p) ≠ 0 := by
    change ((3 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hmax : ¬ p^(e+1) ∣ bandLCM (2*t+1) := by
    apply prime_pow_not_dvd_bandLCM hp (by omega)
    rw [pow_succ, mul_comm _ p]
    exact hu.trans_le (Nat.mul_le_mul_right _ (show 3 ≤ p by omega))
  let c : ZMod p := ((bandLCM (2*t+1) / (2*p^e) : ℕ) : ZMod p)
  have hc : c ≠ 0 := by
    intro hz
    have := (prime_dvd_quotient_iff_not_pow_dvd hp
      (dvd_bandLCM (2*t+1) (p^e) (Nat.pow_pos hp.pos) (by omega)) hmax
      (dvd_bandLCM _ _ (by omega) hl)).mp ((ZMod.natCast_eq_zero_iff _ _).mp hz)
    exact this ⟨2,mul_comm _ _⟩
  have hres : ((conductorProduct (2*t+1) : ℤ) : ZMod p) =
      (c^t/3)^2 * ((seed (2*t+1) : ℕ) : ZMod p) := by
    rw [full, secondBandIntegral_resultant_mod he hl hu (dvd_bandLCM _) hmax h3]
    change c^(2*t) * ((2^(2*t+1)+1)/3) = _
    rw [seed]; push_cast
    field_simp
    ring
  rw [← jacobiSym.legendreSym.to_jacobiSym, ← jacobiSym.legendreSym.to_jacobiSym]
  simp only [legendreSym, Int.cast_natCast, hres, map_mul, map_pow,
    quadraticChar_sq_one (div_ne_zero (pow_ne_zero t hc) h3), one_mul]

theorem third {k m : ℕ} (hl : 6*2^k ≤ m^2) (hu : m^2 < 7*2^k) : ThirdQuarter m := by
  have h : Nat.log 2 (m^2) = k+2 := Nat.log_eq_of_pow_le_of_lt_pow
    (by rw [pow_add]; omega) (by rw [pow_succ 2,pow_add 2]; omega)
  unfold ThirdQuarter
  rw [h, Nat.add_sub_cancel]
  exact Nat.div_eq_of_lt_le hl hu

theorem shift {p b a : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    jacobiSym (seed ((a*(p-1)+b)^2)) p = jacobiSym (seed (b^2)) p := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h : a*(p-1)+b ≡ b [MOD p-1] := by
    simp
  have he := (h.pow 2)
  have hz := ZMod.pow_card_sub_one_eq_one h2
  have hv : (2:ZMod p)^((a*(p-1)+b)^2) = 2^(b^2) := by
    rw [pow_eq_pow_mod ((a*(p-1)+b)^2) hz, pow_eq_pow_mod (b^2) hz]
    exact congrArg ((2:ZMod p)^·) he
  rw [← jacobiSym.legendreSym.to_jacobiSym, ← jacobiSym.legendreSym.to_jacobiSym]
  simp only [legendreSym, Int.cast_natCast]
  simp only [seed, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_pow, Nat.cast_one, hv]


/-- Given a finite word, one prime works for every requested number of
copies, at arbitrarily large roots. All copies use the same exponent e
and the same third-quarter interval. True specifies a negative sign. -/
theorem prescribed (g : ℕ → Bool) (B N : ℕ) :
    ∃ p : ℕ, N < p ∧ B+1 < p ∧ p.Prime ∧ p%4 = 1 ∧
      ∀ H T : ℕ, ∃ a k e : ℕ, T < a*(p-1) ∧ 0 < e ∧
        ∀ j ≤ H, ∀ b, 3 ≤ b → b ≤ B → Odd b →
          let m := (a+j)*(p-1)+b
          Odd m ∧ ThirdQuarter m ∧ 6*2^k ≤ m^2 ∧ m^2 < 7*2^k ∧
          2*p^e ≤ m^2 ∧ m^2 < 3*p^e ∧
          jacobiSym (conductorProduct (m^2)) p = (if g b then -1 else 1) ∧
          (Detects m p ↔ g b = true) := by
  obtain ⟨p,ht,hp,hp4,hg⟩ := prime_pattern (fun i => g (Nat.sqrt i)) (B^2) (N+B+5)
  have hp5 : 5 ≤ p := by omega
  have ho := hp.odd_of_ne_two (by omega)
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨p,by omega,by omega,hp,hp4,fun H T ↦ ?_⟩
  obtain ⟨a,k,e,ha,he,h⟩ := DyadicBandPlacement.blocks hp.two_le ho B H T
  refine ⟨a,k,e,ha,he,fun j hj b hl hu hb ↦ ?_⟩
  let m := (a+j)*(p-1)+b
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h j hj b hu
  have hm : Odd m := by
    have hd : 2 ∣ p-1 := by omega
    have := dvd_mul_of_dvd_right hd (a+j)
    rw [Nat.odd_iff] at hb ⊢
    unfold m
    omega
  have hs : jacobiSym (seed (m^2)) p = if g b then -1 else 1 := by
    unfold m
    rw [shift hp hp5, hg (b^2) (by nlinarith) (Nat.pow_le_pow_left hu _), Nat.sqrt_eq']
  refine ⟨hm,third h₁ h₂,h₁,h₂,h₃,h₄,(full_sign hp hp5 he hm.pow h₃ h₄).trans hs,?_⟩
  have hn : ¬ IsSquare (3*(2^(m^2)+1) : ZMod p) ↔ g b = true := by
    have hi := ZMod.nonsquare_iff_jacobiSym_eq_neg_one (p := p) (a := (seed (m^2) : ℤ))
    rw [hs, Int.cast_natCast] at hi
    simp only [seed, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hi
    rw [← hi]
    cases g b <;> decide
  exact ⟨fun hd ↦ hn.mp hd.2.2.2,fun hgb ↦ ⟨hp,hp5,⟨e,he,h₃,h₄⟩,hn.mpr hgb⟩⟩

/-- L consecutive odd roots in each of H+1 disjoint blocks. The same
prime detects all the roots and all their p-power multiples. -/
theorem symmetric_blocks (L N : ℕ) :
    ∃ p : ℕ, N < p ∧ 2*L+2 < p ∧ p.Prime ∧
      ∀ H T : ℕ, ∃ a k e : ℕ, T < a*(p-1) ∧ 0 < e ∧
        ∀ j ≤ H, ∀ i < L, let m := (a+j)*(p-1)+(2*i+3)
          Odd m ∧ ThirdQuarter m ∧ 6*2^k ≤ m^2 ∧ m^2 < 7*2^k ∧
          2*p^e ≤ m^2 ∧ m^2 < 3*p^e ∧
          jacobiSym (conductorProduct (m^2)) p = -1 ∧ Detects m p ∧
          ∀ v : ℕ, ¬ IsSquare (truncatedLog ((m*p^v)^2)).discr ∧
            Nonempty ((truncatedLog ((m*p^v)^2)).Gal ≃* Equiv.Perm (Fin ((m*p^v)^2))) := by
  obtain ⟨p,hn,hL,hp,_,h⟩ := prescribed (fun _ ↦ true) (2*L+1) N
  refine ⟨p,hn,by omega,hp,fun H T ↦ ?_⟩
  obtain ⟨a,k,e,ha,he,hb⟩ := h H T
  refine ⟨a,k,e,ha,he,fun j hj i hi ↦ ?_⟩
  obtain ⟨ho,hq,h₁,h₂,h₃,h₄,hs,hd⟩ :=
    hb j hj (2*i+3) (by omega) (by omega) (by rw [Nat.odd_iff]; omega)
  have hh := hd.mpr rfl
  exact ⟨ho,hq,h₁,h₂,h₃,h₄,hs,hh,hh.tower (Nat.odd_iff.mp ho)⟩

private lemma prefactor {m : ℕ} (hm : Odd m) :
    ∃ z : ℚ, (conductorProduct (m^2) : ℚ) = z^2 * (truncatedLog (m^2)).discr := by
  obtain ⟨k,hk⟩ := hm
  let t := k*k+k
  have ht : m^2 = 4*t+1 := by rw [hk]; unfold t; ring
  have he : Even (m^2*(m^2-1)/2) := by
    have h : m^2*(m^2-1) = (m^2*t + m^2*t)*2 := by
      rw [show m^2-1 = 4*t by omega]
      ring
    exact ⟨m^2*t, by omega⟩
  refine ⟨(denominator (m^2) : ℚ)^(2*t) / m, ?_⟩
  rw [conductorProduct_eq_actual_discriminant (by omega), he.neg_one_pow, one_mul,
    div_pow, ← pow_mul, Nat.cast_pow, show m^2-1 = 2*t*2 by omega]
  ring

private lemma sign_prod (s : Finset ℕ) (f : ℕ → ℤ) (p : ℕ) :
    jacobiSym (∏ i ∈ s, f i) p = ∏ i ∈ s, jacobiSym (f i) p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, jacobiSym.mul_left, ih]

/-- Test a product of actual discriminants, with any integral twist D.
The shifts a may be chosen separately at each offset. -/
theorem translated_product {p e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : 0 < e)
    (s : Finset ℕ) (a : ℕ → ℕ) (D : ℤ)
    (hb : ∀ b ∈ s, let m := a b*(p-1)+b
      Odd m ∧ 2*p^e ≤ m^2 ∧ m^2 < 3*p^e)
    (hs : jacobiSym D p * (∏ b ∈ s, jacobiSym (seed (b^2)) p) = -1) :
    ¬ IsSquare ((D:ℚ) * ∏ b ∈ s, (truncatedLog ((a b*(p-1)+b)^2)).discr) := by
  let m (b : ℕ) := a b*(p-1)+b
  let C (b : ℕ) := conductorProduct ((m b)^2)
  let d (b : ℕ) := (truncatedLog ((m b)^2)).discr
  have hsign : jacobiSym (D * ∏ b ∈ s, C b) p = -1 := by
    rw [jacobiSym.mul_left, sign_prod, ← hs]
    refine congrArg (jacobiSym D p * ·) (Finset.prod_congr rfl fun b h ↦ ?_)
    obtain ⟨ho,hl,hu⟩ := hb b h
    exact (full_sign hp hp5 he ho.pow hl hu).trans (shift hp hp5)
  have hfac : ∃ z : ℚ, (∏ b ∈ s, (C b:ℚ)) = z^2 * (∏ b ∈ s, d b) := by
    have hc : ∀ b ∈ s, ∃ z : ℚ, (C b:ℚ) = z^2 * d b :=
      fun b h ↦ prefactor (hb b h).1
    choose! z hz using hc
    exact ⟨∏ b ∈ s, z b, (Finset.prod_congr rfl hz).trans (by
      rw [Finset.prod_mul_distrib, Finset.prod_pow])⟩
  obtain ⟨z,hz⟩ := hfac
  rintro ⟨y,hy⟩
  change (D:ℚ) * ∏ b ∈ s, d b = y*y at hy
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hsign
  apply IsSquare.map (Int.castRingHom (ZMod p))
  apply Rat.isSquare_intCast_iff.mp
  refine ⟨z*y,?_⟩
  rw [Int.cast_mul, Int.cast_prod, hz, mul_left_comm, hy]
  ring

end Yamamura.Research.TranslatedSquareBlocks
