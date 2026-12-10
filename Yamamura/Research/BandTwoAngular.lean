import Yamamura.Research.ActualAngularSelector
import Yamamura.Research.PAdicBandReduction
import Mathlib.Algebra.Field.GeomSum

set_option autoImplicit false

namespace Yamamura.Research.BandTwoAngular

open Polynomial
open ClearedTruncatedLog ActualAngularSelector

noncomputable def geom (R : Type*) [Semiring R] (N : ℕ) : R[X] :=
  ∑ k ∈ Finset.range N, X ^ k

theorem geom_coeff (R : Type*) [Semiring R] (N j : ℕ) :
    (geom R N).coeff j = if j < N then 1 else 0 := by
  simp only [geom, finsetSum_coeff, coeff_X_pow, Finset.sum_ite_eq, Finset.mem_range]

theorem geom_monic_degree (R : Type*) [Semiring R] [Nontrivial R] {N : ℕ} (hN : 0 < N) :
    (geom R N).Monic ∧ (geom R N).natDegree = N - 1 := by
  have hh : (geom R N).coeff (N - 1) = 1 := by
    rw [geom_coeff, ite_eq_left (by omega)]
  have hd : (geom R N).natDegree = N - 1 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      rw [geom_coeff, ite_eq_right (by omega)]
    · rw [hh]
      exact one_ne_zero
  exact ⟨by rw [Monic, leadingCoeff, hd, hh], hd⟩

theorem geom_map {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (N : ℕ) :
    (geom R N).map φ = geom S N := by
  simp only [geom, Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_X]

private theorem lcm_dependencies_agree (n : ℕ) :
    PAdicBandReduction.lcmRange n = denominator n := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
    have h : (j - 1) + 1 ∣ denominator n :=
      Finset.dvd_lcm (Finset.mem_range.mpr (by omega))
    rwa [Nat.sub_add_cancel h1] at h
  · apply Finset.lcm_dvd
    intro k hk
    exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega, by simpa using Finset.mem_range.mp hk⟩)

private theorem cleared_dependencies_agree (n : ℕ) :
    PAdicBandReduction.clearedTruncatedLog n = integralPoly n (denominator n) := by
  unfold PAdicBandReduction.clearedTruncatedLog integralPoly
  rw [lcm_dependencies_agree]

theorem projected_indices {n p N : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hN : 0 < N) (hcompl : ordCompl[p] n = N) :
    (n.divisors.erase 1).filter (fun d ↦ ¬p ∣ d) = N.divisors.erase 1 := by
  classical
  ext d
  simp only [Finset.mem_filter, Finset.mem_erase, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, hd, _⟩, hpd⟩
    refine ⟨h1, ?_, hN.ne'⟩
    rw [← hcompl]
    exact Nat.dvd_ordCompl_of_dvd_not_dvd hd hpd
  · rintro ⟨h1, hd, _⟩
    rw [← hcompl] at hd
    exact ⟨⟨h1, hd.trans (Nat.ordCompl_dvd n p), hn⟩,
      fun hpd ↦ Nat.not_dvd_ordCompl hp hn (hpd.trans hd)⟩

theorem signedProjection_eq_geom_resultant {n p N : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hN : 0 < N) (hcompl : ordCompl[p] n = N) :
    signedProjection n p = (geom ℤ N).resultant (integralPoly n (denominator n)) := by
  unfold signedProjection
  rw [projected_indices hp hn hN hcompl]
  rw [← resultant_prod_left _ _ _ _ (by simp [(cyclotomic.monic _ ℤ).leadingCoeff]) le_rfl,
    prod_cyclotomic_eq_geom_sum hN ℤ]
  rfl

/-- The left polynomial being monic is what allows the degree on the right
to drop after reduction of coefficients. -/
theorem map_resultant_monic {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    (f g : R[X]) (hf : f.Monic) (φ : R →+* S) :
    φ (f.resultant g) = (f.map φ).resultant (g.map φ) := by
  have hdeg := hf.natDegree_map φ
  have hle := natDegree_map_le (p := g) (f := φ)
  have hpad : (g.map φ).natDegree + (g.natDegree - (g.map φ).natDegree) = g.natDegree :=
    Nat.add_sub_of_le hle
  rw [← resultant_map_map, ← hdeg]
  calc
    _ = (f.map φ).resultant (g.map φ) (f.map φ).natDegree
        ((g.map φ).natDegree + (g.natDegree - (g.map φ).natDegree)) :=
      congrArg (fun j ↦ (f.map φ).resultant (g.map φ) (f.map φ).natDegree j) hpad.symm
    _ = _ := by
      rw [resultant_add_right_deg _ _ _ _ _ le_rfl]
      change (f.map φ).leadingCoeff ^ _ * _ = _
      rw [(hf.map φ).leadingCoeff, one_pow, one_mul]

private theorem geom_resultant_band_model {p e N : ℕ} [Fact p.Prime]
    (hN : 0 < N) (hEven : Even (N - 1)) (c : ZMod p) (hc : c ≠ 0) :
    (geom (ZMod p) N).resultant
        ((C c * (X * (X - C (-2 : ZMod p)))) ^ (p ^ e)) =
      c ^ (N - 1) * (geom (ZMod p) N).eval (-2) := by
  let F := geom (ZMod p) N
  let L : (ZMod p)[X] := X - C (-2)
  let Q := X * L
  obtain ⟨_, hd⟩ := geom_monic_degree (ZMod p) hN
  change F.natDegree = N - 1 at hd
  have hL : L.Monic := monic_X_sub_C _
  have hX : F.resultant X = 1 := by
    have h := resultant_X_pow_right F F.natDegree 1 le_rfl
    rw [pow_one, hd, mul_one, hEven.neg_one_pow, geom_coeff, ite_eq_left hN,
      one_pow, mul_one] at h
    simpa only [hd, natDegree_X] using h
  have hLr : F.resultant L = F.eval (-2) := by
    change F.resultant (X - C (-2 : ZMod p)) = _
    rw [natDegree_X_sub_C, resultant_X_sub_C_right _ _ _ le_rfl, hd,
      hEven.neg_one_pow, one_mul]
  have hQ : Q ≠ 0 := mul_ne_zero X_ne_zero hL.ne_zero
  have hQr : F.resultant Q = F.eval (-2) := by
    unfold Q
    rw [natDegree_mul X_ne_zero hL.ne_zero, resultant_mul_right _ _ _ _ le_rfl, hX, hLr,
      one_mul]
  have hM : C c * Q ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc) hQ
  change F.resultant ((C c * Q) ^ (p ^ e)) = _
  rw [resultant_pow_right _ _ _ _ le_rfl (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hM)),
    natDegree_C_mul hc, resultant_C_mul_right, hQr, hd, ZMod.pow_card_pow]

/-- The actual signed projector in band two is a nonzero scalar to an even
power times the single value G_N(-2). -/
theorem signedProjection_band_two {p e n N : ℕ} [Fact p.Prime] (hp : p.Prime)
    (hp3 : 3 ≤ p) (he : 1 ≤ e) (hlo : 2 * p ^ e ≤ n) (hhi : n < 3 * p ^ e)
    (hN : 0 < N) (hEven : Even (N - 1)) (hcompl : ordCompl[p] n = N) :
    ∃ c : ZMod p, c ≠ 0 ∧ (signedProjection n p : ZMod p) =
      c ^ (N - 1) * (geom (ZMod p) N).eval (-2) := by
  let u := ((PAdicBandReduction.lcmRange n / p ^ e : ℕ) : ZMod p)
  have hlo' : p ^ e ≤ n := by omega
  have hhi' : n < p ^ (e + 1) := by
    calc
      n < 3 * p ^ e := hhi
      _ ≤ p * p ^ e := Nat.mul_le_mul_right _ hp3
      _ = p ^ (e + 1) := by rw [pow_succ, Nat.mul_comm]
  have hn0 : n ≠ 0 := (lt_of_lt_of_le (pow_pos hp.pos e) hlo').ne'
  have hu : u ≠ 0 := by
    change ((PAdicBandReduction.lcmRange n / p ^ e : ℕ) : ZMod p) ≠ 0
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact PAdicBandReduction.prime_not_dvd_lcmRange_div_pow hp hlo' hhi'
  have hp2 : (2 : ZMod p) ≠ 0 := by
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) from rfl, ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun H ↦ (not_lt_of_ge (Nat.le_of_dvd (by decide) H)) (by omega)
  let c := u / 2
  have hc : c ≠ 0 := div_ne_zero hu hp2
  refine ⟨c, hc, ?_⟩
  have hm := PAdicBandReduction.clearedTruncatedLog_mod_p_band_two hp hp3 he hlo hhi
  rw [cleared_dependencies_agree] at hm
  have hm' : (integralPoly n (denominator n)).map (Int.castRingHom (ZMod p)) =
      (C c * (X * (X - C (-2 : ZMod p)))) ^ (p ^ e) := by
    rw [hm, mul_pow, mul_pow, sub_pow_char_pow (p := p) (n := e), ← C_pow, ← C_pow,
      ZMod.pow_card_pow, ZMod.pow_card_pow]
    rw [map_neg, sub_neg_eq_add]
    have hh : C ((2 : ZMod p)⁻¹) * (X ^ (p ^ e) + C 2) =
        1 + C ((2 : ZMod p)⁻¹) * X ^ (p ^ e) := by
      rw [mul_add, ← C_mul, inv_mul_cancel₀ hp2, C_1, add_comm]
    calc
      _ = C u * X ^ (p ^ e) * (C ((2 : ZMod p)⁻¹) * (X ^ (p ^ e) + C 2)) := by rw [hh]
      _ = C c * (X ^ (p ^ e) * (X ^ (p ^ e) + C 2)) := by
        simp only [c, div_eq_mul_inv, C_mul]
        ac_rfl
  rw [signedProjection_eq_geom_resultant hp hn0 hN hcompl]
  change (Int.castRingHom (ZMod p)) _ = _
  rw [map_resultant_monic _ _ (geom_monic_degree ℤ hN).1,
    geom_map, hm']
  exact geom_resultant_band_model hN hEven c hc

theorem discr_not_square_of_band_two {p e n N s : ℕ} [Fact p.Prime]
    (hp : p.Prime) (hp3 : 3 ≤ p) (he : 1 ≤ e) (hlo : 2 * p ^ e ≤ n)
    (hhi : n < 3 * p ^ e) (hN : 0 < N) (hEven : Even (N - 1))
    (hcompl : ordCompl[p] n = N) (hn : 2 ≤ n) (hsn : n = s * s) (hs : Odd s)
    (hm : IsSquare (-1 : ZMod p)) (h : ¬ IsSquare ((geom (ZMod p) N).eval (-2))) :
    ¬ IsSquare (Yamamura.truncatedLog n).discr := by
  obtain ⟨c, hc, hr⟩ := signedProjection_band_two hp hp3 he hlo hhi hN hEven hcompl
  apply discr_not_square_of_signed_projection hn hsn hs hp hm
  rw [hr]
  intro hw
  have hcs : IsSquare (c ^ (N - 1)) := by
    obtain ⟨k,hk⟩ := hEven
    exact ⟨c ^ k, by rw [hk, pow_add]⟩
  apply h
  simpa only [mul_div_cancel_left₀ _ (pow_ne_zero _ hc)] using hw.div hcs

end Yamamura.Research.BandTwoAngular

