module

public import Yamamura.Research.Separable
import all Yamamura.Target
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact small-degree cases of Yamamura's conjecture

We prove `Yamamura.conjecture` directly for `n = 1` and `n = 2`, together with the
irreducibility of `truncatedLog 2` and `truncatedLog 3` over `ℚ`.
-/

namespace Yamamura.Research

open Polynomial

public theorem truncatedLog_one :
    truncatedLog 1 = 1 + X := by
  unfold truncatedLog
  simp

public theorem truncatedLog_two :
    truncatedLog 2 = 1 + X + C ((1 : ℚ) / 2) * X ^ 2 := by
  unfold truncatedLog
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  norm_num
  ring

public theorem truncatedLog_three :
    truncatedLog 3 = 1 + X + C ((1 : ℚ) / 2) * X ^ 2 + C ((1 : ℚ) / 3) * X ^ 3 := by
  unfold truncatedLog
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num
  ring

/-- A polynomial of degree `2` or `3` over a field with no roots is irreducible. -/
private lemma irreducible_of_natDegree_le_three {p : ℚ[X]}
    (hdeg2 : 2 ≤ p.natDegree) (hdeg3 : p.natDegree ≤ 3)
    (hroot : ∀ x : ℚ, p.eval x ≠ 0) : Irreducible p := by
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdeg2
    omega
  refine ⟨?_, ?_⟩
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    have ha0 : a ≠ 0 := fun h => hp0 (by simp [hab, h])
    have hb0 : b ≠ 0 := fun h => hp0 (by simp [hab, h])
    have hdeg_add : p.natDegree = a.natDegree + b.natDegree := by
      rw [hab, natDegree_mul ha0 hb0]
    by_cases ha1 : a.natDegree = 0
    · left
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by
        rw [Polynomial.degree_eq_natDegree ha0, ha1]; rfl)
    · by_cases hb1 : b.natDegree = 0
      · right
        exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by
          rw [Polynomial.degree_eq_natDegree hb0, hb1]; rfl)
      · exfalso
        have hlin : a.natDegree = 1 ∨ b.natDegree = 1 := by omega
        rcases hlin with ha_eq | hb_eq
        · have hx : ∃ x : ℚ, a.eval x = 0 := by
            refine ⟨-a.coeff 0 / a.coeff 1, ?_⟩
            have ha_lead : a.coeff 1 ≠ 0 := by
              rw [← ha_eq]; exact leadingCoeff_ne_zero.mpr ha0
            rw [Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq ha_eq)]
            simp
            field_simp
            ring
          rcases hx with ⟨x, hx⟩
          exact hroot x (by rw [hab, eval_mul, hx, zero_mul])
        · have hx : ∃ x : ℚ, b.eval x = 0 := by
            refine ⟨-b.coeff 0 / b.coeff 1, ?_⟩
            have hb_lead : b.coeff 1 ≠ 0 := by
              rw [← hb_eq]; exact leadingCoeff_ne_zero.mpr hb0
            rw [Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hb_eq)]
            simp
            field_simp
            ring
          rcases hx with ⟨x, hx⟩
          exact hroot x (by rw [hab, eval_mul, hx, mul_zero])

/-- `truncatedLog 2` is strictly positive on `ℚ`, since `2 F_2(x) = (x + 1)^2 + 1 > 0`. -/
public theorem eval_truncatedLog_two_pos (x : ℚ) :
    0 < (truncatedLog 2).eval x := by
  rw [truncatedLog_two]
  simp only [eval_add, eval_one, eval_X, eval_mul, eval_C, eval_pow]
  nlinarith [sq_nonneg (x + 1)]

/-- `truncatedLog 2` is irreducible over `ℚ`. -/
public theorem irreducible_truncatedLog_two : Irreducible (truncatedLog 2) := by
  refine irreducible_of_natDegree_le_three ?_ ?_ ?_
  · rw [natDegree_truncatedLog]
  · rw [natDegree_truncatedLog]; omega
  · intro x
    exact ne_of_gt (eval_truncatedLog_two_pos x)

/-- `truncatedLog 3` has no rational root (by 3-adic Eisenstein valuation on `6 F_3`). -/
public theorem eval_truncatedLog_three_ne_zero (x : ℚ) :
    (truncatedLog 3).eval x ≠ 0 := by
  intro hx
  rw [truncatedLog_three] at hx
  simp only [eval_add, eval_one, eval_X, eval_mul, eval_C, eval_pow] at hx
  set a : ℤ := x.num with ha_def
  set b : ℕ := x.den with hb_def
  have hb_pos : 0 < b := hb_def ▸ x.pos
  have hb_ne : (b : ℚ) ≠ 0 := by positivity
  have hx_eq : x = (a : ℚ) / (b : ℚ) := by
    rw [ha_def, hb_def]
    exact (Rat.num_div_den x).symm
  rw [hx_eq] at hx
  have hclear : (6 * (b : ℚ) ^ 3 + 6 * a * b ^ 2 + 3 * a ^ 2 * b + 2 * a ^ 3 : ℚ) = 0 := by
    have hmul := congrArg (fun t => t * (6 * (b : ℚ) ^ 3)) hx
    rw [zero_mul] at hmul
    field_simp at hmul
    linarith
  have hint : 6 * (b : ℤ) ^ 3 + 6 * a * (b : ℤ) ^ 2 + 3 * a ^ 2 * (b : ℤ) + 2 * a ^ 3 = 0 := by
    exact_mod_cast hclear
  have h3_dvd_2a3 : (3 : ℤ) ∣ 2 * a ^ 3 := by
    refine ⟨-(2 * (b : ℤ) ^ 3 + 2 * a * (b : ℤ) ^ 2 + a ^ 2 * (b : ℤ)), ?_⟩
    linarith
  have h3_dvd_a_nat : 3 ∣ a.natAbs := by
    have h1 : 3 ∣ 2 * a.natAbs ^ 3 := by
      have := Int.dvd_natAbs.mpr h3_dvd_2a3
      rw [Int.natAbs_mul, Int.natAbs_pow] at this
      exact Int.natCast_dvd_natCast.mp (by simpa using this)
    rcases Nat.prime_three.dvd_mul.mp h1 with h32 | h3a3
    · omega
    · exact Nat.prime_three.dvd_of_dvd_pow h3a3
  have h3_dvd_a : (3 : ℤ) ∣ a := Int.natCast_dvd.mpr h3_dvd_a_nat
  rcases h3_dvd_a with ⟨k, hk⟩
  rw [hk] at hint
  have h9_dvd_6b3 : (9 : ℤ) ∣ 6 * (b : ℤ) ^ 3 := by
    refine ⟨-(2 * k * (b : ℤ) ^ 2 + 3 * k ^ 2 * (b : ℤ) + 6 * k ^ 3), ?_⟩
    linarith
  have h3_dvd_2b3 : (3 : ℤ) ∣ 2 * (b : ℤ) ^ 3 := by
    rcases h9_dvd_6b3 with ⟨m, hm⟩
    exact ⟨m, by linarith⟩
  have h3_dvd_b : (3 : ℤ) ∣ (b : ℤ) := by
    have h1 : 3 ∣ 2 * b ^ 3 := by
      have := Int.dvd_natAbs.mpr h3_dvd_2b3
      rw [Int.natAbs_mul, Int.natAbs_pow] at this
      exact Int.natCast_dvd_natCast.mp (by simpa using this)
    rcases Nat.prime_three.dvd_mul.mp h1 with h32 | h3b3
    · omega
    · exact Int.natCast_dvd_natCast.mpr (Nat.prime_three.dvd_of_dvd_pow h3b3)
  have h3_dvd_b_nat : 3 ∣ b := Int.natCast_dvd_natCast.mp h3_dvd_b
  have hcop : Nat.Coprime a.natAbs b := by
    have hr := x.reduced
    rw [← ha_def, ← hb_def] at hr
    exact hr
  have h3_dvd_1 : 3 ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd h3_dvd_a_nat h3_dvd_b_nat
  omega

/-- `truncatedLog 3` is irreducible over `ℚ`. -/
public theorem irreducible_truncatedLog_three : Irreducible (truncatedLog 3) := by
  refine irreducible_of_natDegree_le_three ?_ ?_ ?_
  · rw [natDegree_truncatedLog]; omega
  · rw [natDegree_truncatedLog]
  · exact eval_truncatedLog_three_ne_zero

/-- Yamamura's conjecture holds for `n = 1`. -/
public theorem yamamura_one :
    Nonempty ((truncatedLog 1).Gal ≃* Equiv.Perm (Fin 1)) := by
  have hsplits : (truncatedLog 1).Splits := by
    apply Polynomial.Splits.of_natDegree_le_one
    rw [natDegree_truncatedLog]
  let _ : Unique (truncatedLog 1).Gal := Polynomial.Gal.uniqueGalOfSplits (truncatedLog 1) hsplits
  exact ⟨MulEquiv.ofUnique⟩

/-- Yamamura's conjecture holds for `n = 2`. -/
public theorem yamamura_two :
    Nonempty ((truncatedLog 2).Gal ≃* Equiv.Perm (Fin 2)) := by
  let p : ℚ[X] := truncatedLog 2
  have hp_deg : p.natDegree = 2 := natDegree_truncatedLog 2
  have hp_sep : p.Separable := separable_truncatedLog (by omega)
  have hp_irr : Irreducible p := irreducible_truncatedLog_two
  have : Fact (p.map (algebraMap ℚ p.SplittingField)).Splits :=
    ⟨Polynomial.SplittingField.splits p⟩
  have hcard_roots : Fintype.card (p.rootSet p.SplittingField) = 2 := by
    rw [Polynomial.card_rootSet_eq_natDegree hp_sep
      (Polynomial.SplittingField.splits p), hp_deg]
  have e : p.rootSet p.SplittingField ≃ Fin 2 := by
    exact Fintype.equivOfCardEq (by rw [hcard_roots, Fintype.card_fin])
  let g : Equiv.Perm (p.rootSet p.SplittingField) ≃* Equiv.Perm (Fin 2) :=
    { toEquiv := e.permCongr
      map_mul' := fun σ τ => by ext x; simp [Equiv.permCongr_apply] }
  let f : p.Gal →* Equiv.Perm (Fin 2) :=
    g.toMonoidHom.comp (Polynomial.Gal.galActionHom p p.SplittingField)
  have hf_inj : Function.Injective f :=
    g.injective.comp (Polynomial.Gal.galActionHom_injective p p.SplittingField)
  have hdvd : 2 ∣ Fintype.card p.Gal := by
    rw [← Nat.card_eq_fintype_card]
    simpa [hp_deg] using
      Polynomial.Gal.prime_degree_dvd_card hp_irr (by rw [hp_deg]; exact Nat.prime_two)
  have hle : Fintype.card p.Gal ≤ Fintype.card (Equiv.Perm (Fin 2)) :=
    Fintype.card_le_of_injective f hf_inj
  have hperm2 : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by
    rw [Fintype.card_perm, Fintype.card_fin]
    decide
  have hpos : 0 < Fintype.card p.Gal := Fintype.card_pos
  have hge : 2 ≤ Fintype.card p.Gal := Nat.le_of_dvd hpos hdvd
  have hcard_eq : Fintype.card p.Gal = Fintype.card (Equiv.Perm (Fin 2)) := by omega
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩
  exact ⟨MulEquiv.ofBijective f hf_bij⟩


/-- Yamamura's conjecture holds for `n = 3`. -/
public theorem yamamura_three :
    Nonempty ((truncatedLog 3).Gal ≃* Equiv.Perm (Fin 3)) := by
  let p : ℚ[X] := truncatedLog 3
  have hp_deg : p.natDegree = 3 := natDegree_truncatedLog 3
  have hp_sep : p.Separable := separable_truncatedLog (by omega)
  have hp_irr : Irreducible p := irreducible_truncatedLog_three
  have : Fact (p.map (algebraMap ℚ p.SplittingField)).Splits :=
    ⟨Polynomial.SplittingField.splits p⟩
  have hcard_roots : Fintype.card (p.rootSet p.SplittingField) = 3 := by
    rw [Polynomial.card_rootSet_eq_natDegree hp_sep
      (Polynomial.SplittingField.splits p), hp_deg]
  have e : p.rootSet p.SplittingField ≃ Fin 3 :=
    Fintype.equivOfCardEq (by rw [hcard_roots, Fintype.card_fin])
  let g : Equiv.Perm (p.rootSet p.SplittingField) ≃* Equiv.Perm (Fin 3) :=
    { toEquiv := e.permCongr
      map_mul' := fun σ τ => by ext x; simp [Equiv.permCongr_apply] }
  let f : p.Gal →* Equiv.Perm (Fin 3) :=
    g.toMonoidHom.comp (Polynomial.Gal.galActionHom p p.SplittingField)
  have hf_inj : Function.Injective f :=
    g.injective.comp (Polynomial.Gal.galActionHom_injective p p.SplittingField)
  have hdvd : 3 ∣ Fintype.card p.Gal := by
    rw [← Nat.card_eq_fintype_card]
    simpa [hp_deg] using
      Polynomial.Gal.prime_degree_dvd_card hp_irr (by rw [hp_deg]; exact Nat.prime_three)
  have hle : Fintype.card p.Gal ≤ Fintype.card (Equiv.Perm (Fin 3)) :=
    Fintype.card_le_of_injective f hf_inj
  have hperm3 : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Fintype.card_perm, Fintype.card_fin]
    decide
  have hpos : 0 < Fintype.card p.Gal := Fintype.card_pos
  -- Rule out `|Gal| = 3` via the cubic discriminant `-513/4 < 0`.
  have hne3 : Fintype.card p.Gal ≠ 3 := by
    intro hcard3
    let K := p.SplittingField
    let q : ℚ[X] := C 3 * p
    have hq_eq : q = X ^ 3 + C ((3 : ℚ) / 2) * X ^ 2 + C 3 * X + C 3 := by
      change C 3 * truncatedLog 3 = _
      rw [truncatedLog_three]
      ext k
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_one]
      rcases k with _ | _ | _ | _ | k <;> norm_num
    have hq_deg : q.natDegree = 3 := by
      rw [hq_eq]
      compute_degree!
    have hq_monic : q.Monic := by
      rw [Polynomial.Monic, leadingCoeff, hq_deg, hq_eq]
      simp
    let qK : K[X] := q.map (algebraMap ℚ K)
    have hqK_monic : qK.Monic := hq_monic.map (algebraMap ℚ K)
    have hqK_deg : qK.natDegree = 3 := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ K).injective, hq_deg]
    have hqK_splits : qK.Splits := by
      change (C 3 * p).map (algebraMap ℚ K) |>.Splits
      rw [Polynomial.map_mul, Polynomial.map_C]
      exact (Polynomial.Splits.C _).mul (Polynomial.SplittingField.splits p)
    have hroots_card : qK.roots.card = 3 := by
      rw [← hqK_splits.natDegree_eq_card_roots, hqK_deg]
    rcases Multiset.card_eq_three.mp hroots_card with ⟨r₀, r₁, r₂, hroots⟩
    have hqK_prod : qK = (X - C r₀) * (X - C r₁) * (X - C r₂) := by
      have h := hqK_splits.eq_prod_roots_of_monic hqK_monic
      rw [hroots] at h
      simpa [mul_assoc] using h
    have hqK_exp : qK = X ^ 3 + C (algebraMap ℚ K (3 / 2)) * X ^ 2 +
        C (algebraMap ℚ K 3) * X + C (algebraMap ℚ K 3) := by
      change q.map (algebraMap ℚ K) = _
      rw [hq_eq]
      simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
        Polynomial.map_X]
    have hprod_exp : (X - C r₀) * (X - C r₁) * (X - C r₂) =
        X ^ 3 + C (-(r₀ + r₁ + r₂)) * X ^ 2 +
          C (r₀ * r₁ + r₀ * r₂ + r₁ * r₂) * X + C (-(r₀ * r₁ * r₂)) := by
      simp only [map_neg, map_add, map_mul]
      ring
    have heq_poly := hqK_exp.symm.trans (hqK_prod.trans hprod_exp)
    have he1 : r₀ + r₁ + r₂ = -((3 : K) / 2) := by
      have hc := congrArg (fun f : K[X] => f.coeff 2) heq_poly
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc
      norm_num at hc
      linear_combination hc
    have he2 : r₀ * r₁ + r₀ * r₂ + r₁ * r₂ = (3 : K) := by
      have hc := congrArg (fun f : K[X] => f.coeff 1) heq_poly
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc
      norm_num at hc
      linear_combination -hc
    have he3 : r₀ * r₁ * r₂ = -(3 : K) := by
      have hc := congrArg (fun f : K[X] => f.coeff 0) heq_poly
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc
      norm_num at hc
      linear_combination hc
    let δ : K := (r₀ - r₁) * (r₀ - r₂) * (r₁ - r₂)
    have hdisc_id :
        δ ^ 2 = (r₀ + r₁ + r₂) ^ 2 * (r₀ * r₁ + r₀ * r₂ + r₁ * r₂) ^ 2 -
          4 * (r₀ * r₁ + r₀ * r₂ + r₁ * r₂) ^ 3 -
          4 * (r₀ + r₁ + r₂) ^ 3 * (r₀ * r₁ * r₂) -
          27 * (r₀ * r₁ * r₂) ^ 2 +
          18 * (r₀ + r₁ + r₂) * (r₀ * r₁ + r₀ * r₂ + r₁ * r₂) * (r₀ * r₁ * r₂) := by
      dsimp only [δ]
      ring
    have hδ_sq : δ ^ 2 = algebraMap ℚ K (-513 / 4) := by
      rw [hdisc_id, he1, he2, he3]
      norm_num
    have hδ_ne : δ ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by norm_num)] at hδ_sq
      have hne : (-513 / 4 : ℚ) ≠ 0 := by norm_num
      exact hne ((algebraMap ℚ K).injective (by simpa using hδ_sq.symm))
    have hfix : ∀ σ : p.Gal, σ δ = δ := by
      intro σ
      have hsq : (σ δ) ^ 2 = δ ^ 2 := by
        rw [← map_pow, hδ_sq]
        exact (σ : K ≃ₐ[ℚ] K).commutes (-513 / 4 : ℚ)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos_σ | hneg_σ
      · exact hpos_σ
      · exfalso
        have hpow3 : σ ^ 3 = 1 := by
          rw [← hcard3]
          exact pow_card_eq_one
        have h3 : (σ ^ 3) δ = -δ := by
          have h1 : (σ ^ 3) δ = σ (σ (σ δ)) := by
            rw [pow_succ, pow_succ, pow_one]
            rfl
          rw [h1, hneg_σ, map_neg, hneg_σ, neg_neg, hneg_σ]
        rw [hpow3] at h3
        change δ = -δ at h3
        have h2δ : (2 : K) * δ = 0 := by linear_combination h3
        have h2ne : (2 : K) ≠ 0 := by norm_num
        exact hδ_ne ((mul_eq_zero.mp h2δ).resolve_left h2ne)
    have : IsGalois ℚ K := IsGalois.of_separable_splitting_field hp_sep
    have hmem_top : δ ∈ IntermediateField.fixedField (⊤ : Subgroup (K ≃ₐ[ℚ] K)) := by
      intro ⟨σ, _⟩
      exact hfix σ
    rw [IsGalois.fixedField_top] at hmem_top
    rcases IntermediateField.mem_bot.mp hmem_top with ⟨d, hd⟩
    have hd_sq : d ^ 2 = -513 / 4 := by
      apply (algebraMap ℚ K).injective
      rw [map_pow, hd, hδ_sq]
    nlinarith [sq_nonneg d]
  have hcard_eq : Fintype.card p.Gal = Fintype.card (Equiv.Perm (Fin 3)) := by
    rcases hdvd with ⟨k, hk⟩
    omega
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩
  exact ⟨MulEquiv.ofBijective f hf_bij⟩

end Yamamura.Research
