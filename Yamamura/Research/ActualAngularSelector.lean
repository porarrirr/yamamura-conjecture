import Yamamura.Research.CyclotomicAngularNorm
import Yamamura.Research.CyclotomicResultantIntegralNorm
import Yamamura.Research.ActualBinaryResultant
import Yamamura.Research.TruncatedLogConductorProduct
import Mathlib.Algebra.BigOperators.Ring.Nat

set_option autoImplicit false

namespace Yamamura.Research.ActualAngularSelector

open Polynomial NumberField ClearedTruncatedLog CyclotomicResultantIntegralNorm
  TruncatedLogConductorProduct

noncomputable def factorAbs (n d : ℕ) : ℕ :=
  ((cyclotomic d ℤ).resultant (integralPoly n (denominator n))).natAbs

theorem actual_conductor_angular {n d q b : ℕ} (hn : 2 ≤ n) (hd : 1 < d)
    (hq : q.Prime) (hb : q ^ b ∣ d) :
    ((ordCompl[q] (factorAbs n d) : ℕ) : ZMod (q ^ b)) = 1 := by
  let _ : NeZero d := ⟨by omega⟩
  let _ : NeZero (d : ℚ) := ⟨by exact_mod_cast (show d ≠ 0 by omega)⟩
  let _ : IsCyclotomicExtension {d} ℚ (CyclotomicField d ℚ) :=
    CyclotomicField.isCyclotomicExtension d ℚ
  let ζ := IsCyclotomicExtension.zeta d ℚ (CyclotomicField d ℚ)
  have hζ : IsPrimitiveRoot ζ d := IsCyclotomicExtension.zeta_spec d ℚ (CyclotomicField d ℚ)
  let ζi : 𝓞 (CyclotomicField d ℚ) := ⟨ζ, hζ.isIntegral (NeZero.pos d)⟩
  let A := integralPoly n (denominator n)
  have hres : (cyclotomic d ℤ).resultant A = Algebra.norm ℤ (aeval ζi A) :=
    resultant_eq_integral_norm hζ A
  have hnz : Algebra.norm ℤ (aeval ζi A) ≠ 0 :=
    hres ▸ nonzero_actual_resultant n d hn hd
  have hx : aeval ζi A ≠ 0 := by
    intro h
    apply hnz
    simp [h]
  unfold factorAbs
  rw [hres]
  exact CyclotomicAngularNorm.integral_norm_angular (d := d) hq hb _ hx

theorem discriminant_not_square_of_actual_projected_residue {n s q b : ℕ}
    (hn : 2 ≤ n) (hns : n = s * s) (hs : Odd s) (hq : q.Prime)
    (h : ¬ IsSquare ((ordCompl[q] (∏ d ∈ (n.divisors.erase 1).filter
        (fun d ↦ ¬ q ^ b ∣ d), factorAbs n d) : ℕ) : ZMod (q ^ b))) :
    ∃ p : ℕ, p.Prime ∧ p ≠ q ∧ Odd ((conductorProduct n).natAbs.factorization p) ∧
      ¬ IsSquare (p : ZMod (q ^ b)) ∧ ¬ IsSquare (Yamamura.truncatedLog n).discr := by
  classical
  let T := n.divisors.erase 1
  have hd (d : ℕ) (hm : d ∈ T) : 1 < d := by
    have hp := Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase hm)
    have hneq : d ≠ 1 := Finset.ne_of_mem_erase hm
    omega
  have hnz : (∏ d ∈ T, factorAbs n d) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro d hm
    exact Int.natAbs_ne_zero.mpr (nonzero_actual_resultant n d hn (hd d hm))
  have hprod : (conductorProduct n).natAbs = ∏ d ∈ T, factorAbs n d := by
    unfold conductorProduct
    exact map_prod Int.natAbsHom _ _
  obtain ⟨p, hp, hpq, ho, hps⟩ :=
    CyclotomicAngularNorm.projected_nonsquare_forces_odd_prime hq T id (factorAbs n)
      (fun d hm hdb ↦ actual_conductor_angular hn (hd d hm) hq hdb) hnz h
  have hO : Odd ((conductorProduct n).natAbs.factorization p) := hprod.symm ▸ ho
  exact ⟨p, hp, hpq, hO, hps, discr_not_isSquare_of_odd_conductorProduct hns hs hO⟩

/-- At moduli where −1 is a square, one can compute with the signed integer
representative without a separate positivity proof. -/
theorem absResidue_notSquare_of_signed {M : ℕ} (z : ℤ)
    (hneg : IsSquare (-1 : ZMod M)) (h : ¬ IsSquare (z : ZMod M)) :
    ¬ IsSquare (z.natAbs : ZMod M) := by
  have hcast : (z.natAbs : ZMod M) = (|z| : ℤ) := by
    rw [← Int.natCast_natAbs, Int.cast_natCast]
  rw [hcast]
  by_cases hz : 0 ≤ z
  · rwa [abs_of_nonneg hz]
  · rw [abs_of_neg (lt_of_not_ge hz), Int.cast_neg]
    intro H
    apply h
    simpa only [neg_one_mul, neg_neg] using hneg.mul H

noncomputable def signedProjection (n q : ℕ) : ℤ :=
  ∏ d ∈ (n.divisors.erase 1).filter (fun d ↦ ¬ q ∣ d),
    (cyclotomic d ℤ).resultant (integralPoly n (denominator n))

/-- For a prime at which −1 is square, use the signed resultant product
and omit angular stripping when its residue is nonzero. -/
theorem actual_projected_nonsquare_of_signed {n q : ℕ}
    (hq : q.Prime) (hneg : IsSquare (-1 : ZMod q))
    (h : ¬ IsSquare (signedProjection n q : ZMod q)) :
    ¬ IsSquare ((ordCompl[q] (∏ d ∈ (n.divisors.erase 1).filter
      (fun d ↦ ¬ q ∣ d), factorAbs n d) : ℕ) : ZMod q) := by
  classical
  have hh := absResidue_notSquare_of_signed (signedProjection n q) hneg h
  have hf : ¬ q ∣ (signedProjection n q).natAbs := by
    intro hk
    apply hh
    rw [ZMod.natCast_eq_zero_iff _ _ |>.mpr hk]
    exact ⟨0, by simp⟩
  have hprod : (signedProjection n q).natAbs =
       ∏ d ∈ (n.divisors.erase 1).filter (fun d ↦ ¬ q ∣ d), factorAbs n d := by
    unfold signedProjection
    exact map_prod Int.natAbsHom _ _
  have hstrip := (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ hq).mpr (Or.inr hf)
  rw [← hprod, hstrip]
  exact hh

theorem discr_not_square_of_signed_projection {n s q : ℕ} (hn : 2 ≤ n)
    (hns : n = s * s) (hs : Odd s) (hq : q.Prime)
    (hneg : IsSquare (-1 : ZMod q)) (h : ¬ IsSquare (signedProjection n q : ZMod q)) :
    ¬ IsSquare (Yamamura.truncatedLog n).discr := by
  obtain ⟨_, _, _, _, _, hd⟩ :=
    discriminant_not_square_of_actual_projected_residue (b := 1) hn hns hs hq
      (by rw [pow_one]; exact actual_projected_nonsquare_of_signed hq hneg h)
  exact hd

theorem actual_factor_exponent_multiple {n d p : ℕ} (hd : 1 < d) (hp : p.Prime) :
    orderOf (p : ZMod (ordCompl[p] d)) ∣ (factorAbs n d).factorization p := by
  let _ : NeZero d := ⟨by omega⟩
  let _ : NeZero (d : ℚ) := ⟨by exact_mod_cast (show d ≠ 0 by omega)⟩
  let _ : IsCyclotomicExtension {d} ℚ (CyclotomicField d ℚ) :=
    CyclotomicField.isCyclotomicExtension d ℚ
  let ζ := IsCyclotomicExtension.zeta d ℚ (CyclotomicField d ℚ)
  have hζ : IsPrimitiveRoot ζ d := IsCyclotomicExtension.zeta_spec d ℚ (CyclotomicField d ℚ)
  let ζi : 𝓞 (CyclotomicField d ℚ) := ⟨ζ, hζ.isIntegral (NeZero.pos d)⟩
  let A := integralPoly n (denominator n)
  have hres : (cyclotomic d ℤ).resultant A = Algebra.norm ℤ (aeval ζi A) :=
    resultant_eq_integral_norm hζ A
  unfold factorAbs
  rw [hres]
  exact CyclotomicAngularNorm.integral_norm_factorization_dvd (d := d) hp _

/-- An odd exponent in one rational norm forces a square residue at each
prime-to-p divisor of that conductor. -/
theorem isSquare_at_tame_divisor_of_odd_factor_exponent {n d p q : ℕ}
    (hd : 1 < d) (hp : p.Prime) (hqd : q ∣ d) (hpq : ¬ p ∣ q)
    (hodd : Odd ((factorAbs n d).factorization p)) : IsSquare (p : ZMod q) := by
  let t := orderOf (p : ZMod (ordCompl[p] d))
  obtain ⟨r, hr⟩ := actual_factor_exponent_multiple (n := n) hd hp
  change (factorAbs n d).factorization p = t * r at hr
  rw [hr, Nat.odd_mul] at hodd
  obtain ⟨k, hk⟩ := hodd.1
  have hdiv : q ∣ ordCompl[p] d := Nat.dvd_ordCompl_of_dvd_not_dvd hqd hpq
  have hpow : (p : ZMod q) ^ t = 1 := by
    have h := congrArg (ZMod.castHom hdiv (ZMod q))
      (pow_orderOf_eq_one (p : ZMod (ordCompl[p] d)))
    simpa only [t, map_pow, map_natCast, map_one] using h
  refine ⟨(p : ZMod q) ^ (k + 1), ?_⟩
  rw [← pow_add, show k + 1 + (k + 1) = t + 1 by omega, pow_succ, hpow, one_mul]

theorem exists_odd_conductor_of_odd_product {n p : ℕ} (hn : 2 ≤ n)
    (ho : Odd ((conductorProduct n).natAbs.factorization p)) :
    ∃ d ∈ n.divisors.erase 1, Odd ((factorAbs n d).factorization p) := by
  classical
  let T := n.divisors.erase 1
  have hprod : (conductorProduct n).natAbs = ∏ d ∈ T, factorAbs n d := by
    unfold conductorProduct
    exact map_prod Int.natAbsHom _ _
  have hnz (d : ℕ) (hm : d ∈ T) : factorAbs n d ≠ 0 := by
    have hd : 1 < d := by
      have hp := Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase hm)
      have hneq : d ≠ 1 := Finset.ne_of_mem_erase hm
      omega
    exact Int.natAbs_ne_zero.mpr (nonzero_actual_resultant n d hn hd)
  have hs := congrArg (fun f : ℕ →₀ ℕ ↦ f p) (Nat.factorization_prod hnz)
  rw [hprod, hs, Finsupp.finsetSum_apply] at ho
  by_contra! H
  exact (Nat.not_even_iff_odd.mpr ho) (Finset.even_sum _ fun j hj ↦ H j hj)

/-- With just two ramified prime supports, an unramified odd-valuation witness
must be a square residue at at least one of them. -/
theorem odd_product_square_at_one_of_two {n p q r u v : ℕ} (hn : 2 ≤ n)
    (hform : n = q ^ u * r ^ v) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (ho : Odd ((conductorProduct n).natAbs.factorization p)) :
    IsSquare (p : ZMod q) ∨ IsSquare (p : ZMod r) := by
  obtain ⟨d, hm, hodd⟩ := exists_odd_conductor_of_odd_product hn ho
  have hd : 1 < d := by
    have hpos := Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase hm)
    have hne : d ≠ 1 := Finset.ne_of_mem_erase hm
    omega
  have ht : d.minFac.Prime := Nat.minFac_prime (by omega)
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hm)
  have htd := Nat.minFac_dvd d
  have htn : d.minFac ∣ q ^ u * r ^ v := hform ▸ htd.trans hdn
  rcases ht.dvd_mul.mp htn with H | H
  · have hq' := (Nat.prime_dvd_prime_iff_eq ht hq).mp (ht.dvd_of_dvd_pow H)
    exact Or.inl (isSquare_at_tame_divisor_of_odd_factor_exponent hd hp (hq' ▸ htd)
      (fun h ↦ hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)) hodd)
  · have hr' := (Nat.prime_dvd_prime_iff_eq ht hr).mp (ht.dvd_of_dvd_pow H)
    exact Or.inr (isSquare_at_tame_divisor_of_odd_factor_exponent hd hp (hr' ▸ htd)
      (fun h ↦ hpr ((Nat.prime_dvd_prime_iff_eq hp hr).mp h)) hodd)

/-- Two negative projections at mutually split probes force distinct rational
odd-valuation primes, not just two local tests of the discriminant. -/
theorem two_distinct_odd_primes_of_two_projections {n s q r u v : ℕ}
    (hn : 2 ≤ n) (hns : n = s * s) (hs : Odd s) (hform : n = q ^ u * r ^ v)
    (hq : q.Prime) (hr : r.Prime) (hqr : IsSquare (q : ZMod r))
    (hrq : IsSquare (r : ZMod q))
    (Hq : ¬ IsSquare ((ordCompl[q] (∏ d ∈ (n.divisors.erase 1).filter
        (fun d ↦ ¬ q ∣ d), factorAbs n d) : ℕ) : ZMod q))
    (Hr : ¬ IsSquare ((ordCompl[r] (∏ d ∈ (n.divisors.erase 1).filter
        (fun d ↦ ¬ r ∣ d), factorAbs n d) : ℕ) : ZMod r)) :
    ∃ p a : ℕ, p.Prime ∧ a.Prime ∧ p ≠ a ∧
      p ≠ q ∧ p ≠ r ∧ a ≠ q ∧ a ≠ r ∧
      ¬ IsSquare (p : ZMod q) ∧ IsSquare (p : ZMod r) ∧
      IsSquare (a : ZMod q) ∧ ¬ IsSquare (a : ZMod r) ∧
      Odd ((conductorProduct n).natAbs.factorization p) ∧
      Odd ((conductorProduct n).natAbs.factorization a) := by
  obtain ⟨p, hp, hpq, hop, hqp, _⟩ :=
    discriminant_not_square_of_actual_projected_residue (b := 1) hn hns hs hq
      (by rw [pow_one]; exact Hq)
  obtain ⟨a, ha, har, hoa, hra, _⟩ :=
    discriminant_not_square_of_actual_projected_residue (b := 1) hn hns hs hr
      (by rw [pow_one]; exact Hr)
  rw [pow_one] at hqp hra
  have hpr : p ≠ r := by
    intro h
    exact hqp (h ▸ hrq)
  have haq : a ≠ q := by
    intro h
    apply hra
    simpa only [h] using hqr
  have hPr := (odd_product_square_at_one_of_two hn hform hp hq hr hpq hpr hop).resolve_left hqp
  have hAq := (odd_product_square_at_one_of_two hn hform ha hq hr haq har hoa).resolve_right hra
  refine ⟨p, a, hp, ha, ?_, hpq, hpr, haq, har, hqp, hPr, hAq, hra, hop, hoa⟩
  intro E
  exact hqp (E.symm ▸ hAq)

/-- Direct interface for two signed modular resultant computations. -/
theorem two_distinct_odd_primes_of_two_signed_projections {n s q r u v : ℕ}
    (hn : 2 ≤ n) (hns : n = s * s) (hs : Odd s) (hform : n = q ^ u * r ^ v)
    (hq : q.Prime) (hr : r.Prime) (hqr : IsSquare (q : ZMod r))
    (hrq : IsSquare (r : ZMod q))
    (hnegq : IsSquare (-1 : ZMod q)) (hnegr : IsSquare (-1 : ZMod r))
    (Hq : ¬ IsSquare (signedProjection n q : ZMod q))
    (Hr : ¬ IsSquare (signedProjection n r : ZMod r)) :
    ∃ p a : ℕ, p.Prime ∧ a.Prime ∧ p ≠ a ∧
      p ≠ q ∧ p ≠ r ∧ a ≠ q ∧ a ≠ r ∧
      ¬ IsSquare (p : ZMod q) ∧ IsSquare (p : ZMod r) ∧
      IsSquare (a : ZMod q) ∧ ¬ IsSquare (a : ZMod r) ∧
      Odd ((conductorProduct n).natAbs.factorization p) ∧
      Odd ((conductorProduct n).natAbs.factorization a) :=
  two_distinct_odd_primes_of_two_projections hn hns hs hform hq hr hqr hrq
    (actual_projected_nonsquare_of_signed hq hnegq Hq)
    (actual_projected_nonsquare_of_signed hr hnegr Hr)

end Yamamura.Research.ActualAngularSelector

