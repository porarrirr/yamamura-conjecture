import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

set_option autoImplicit false

namespace Yamamura.Research.PrimitiveMersenneAvailability

open Polynomial Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

private def signUnit : (ZMod 12)ˣ := ⟨7, 7, by decide, by decide⟩

private noncomputable def model (d : ℕ) : (ZMod 12)ˣ :=
  signUnit ^ (if d = 1 then 0 else ArithmeticFunction.moebius d)

private theorem sum_model_exp {n : ℕ} (hn : 1 < n) :
    (∑ d ∈ n.divisors, if d = 1 then (0 : ℤ) else ArithmeticFunction.moebius d) = -1 := by
  have hn0 : n ≠ 0 := by omega
  have hsum : ∑ d ∈ n.divisors, ArithmeticFunction.moebius d = 0 := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply_ne (by omega : n ≠ 1)]
  have hmem : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hn0⟩
  have hOne : (if (1 : ℕ) = 1 then (0 : ℤ) else ArithmeticFunction.moebius 1) = 0 := by simp
  rw [← sum_erase_add _ _ hmem, hOne, add_zero]
  rw [← sum_erase_add _ _ hmem, moebius_apply_one] at hsum
  have eqsum : (∑ d ∈ n.divisors.erase 1, if d = 1 then (0 : ℤ) else ArithmeticFunction.moebius d) =
      ∑ d ∈ n.divisors.erase 1, ArithmeticFunction.moebius d := by
    apply sum_congr rfl
    intro d hd
    rw [ite_eq_right (Finset.ne_of_mem_erase hd)]
  rw [eqsum]
  omega

private theorem prod_model_units {n : ℕ} (hn : 1 < n) :
    (∏ d ∈ n.divisors, model d) = signUnit := by
  unfold model
  have eq_pow (S : Finset ℕ) :
      (∏ d ∈ S, signUnit ^ (if d = 1 then (0 : ℤ) else ArithmeticFunction.moebius d)) =
      signUnit ^ (∑ d ∈ S, if d = 1 then (0 : ℤ) else ArithmeticFunction.moebius d) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert d S hm ih => rw [prod_insert hm, sum_insert hm, zpow_add, ih]
  rw [eq_pow, sum_model_exp hn]
  rfl

private theorem mersenne_two_odd_mod_twelve {n : ℕ} (hn : Odd n) (h : 1 < n) :
    (2 : ZMod 12)^n - 1 = 7 := by
  obtain ⟨k,hk⟩ := hn
  have hk' : k ≠ 0 := by omega
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero hk'
  rw [ha] at hk
  rw [show n = 3+2*a by omega, pow_add, pow_mul]
  have hh (b : ℕ) : (8 : ZMod 12) * (4 : ZMod 12)^b = 8 := by
    induction b with
    | zero => simp
    | succ a ha =>
      rw [pow_succ, ← mul_assoc, ha]
      decide
  rw [show (2 : ZMod 12)^3 = 8 by decide, show (2 : ZMod 12)^2 = 4 by decide, hh a]
  decide

private theorem eval_cyclotomic_eq_model {n : ℕ} (hn : Odd n) :
    (cyclotomic n (ZMod 12)).eval 2 = (model n : ZMod 12) := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst n
      simp [model, cyclotomic_one]; decide
    have hnpos : 0 < n := by obtain ⟨a,ha⟩ := hn; omega
    have hn1 : 1 < n := by omega
    let f (d : ℕ) := (cyclotomic d (ZMod 12)).eval 2
    have hprod : (∏ d ∈ n.divisors, f d) = (signUnit : ZMod 12) := by
      unfold f
      rw [← eval_prod, prod_cyclotomic_eq_X_pow_sub_one hnpos, eval_sub, eval_pow, eval_X, eval_one]
      exact mersenne_two_odd_mod_twelve hn hn1
    have gprod := congrArg (fun j : (ZMod 12)ˣ ↦ (j : ZMod 12)) (prod_model_units hn1)
    have gprod' : (∏ d ∈ n.divisors, (model d : ZMod 12)) = (signUnit : ZMod 12) := by
      change (Units.coeHom (ZMod 12)) _ = _ at gprod
      rwa [map_prod] at gprod
    have he (d : ℕ) (hd : d ∈ n.properDivisors) : f d = (model d : ZMod 12) := by
      obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
      obtain ⟨a,ha⟩ := hdiv
      have ho : Odd d := (Nat.odd_mul.mp (show Odd (d*a) by rw [←ha]; exact hn)).1
      exact ih d hlt ho
    rw [← Nat.cons_self_properDivisors hnpos.ne', Finset.prod_cons] at hprod gprod'
    rw [Finset.prod_congr rfl he] at hprod
    let U : (ZMod 12)ˣ := ∏ d ∈ n.properDivisors, model d
    have hh : f n * (U : ZMod 12) = (model n : ZMod 12) * (U : ZMod 12) := by
      have hU : (U : ZMod 12) = ∏ d ∈ n.properDivisors, (model d : ZMod 12) :=
        map_prod (Units.coeHom (ZMod 12)) _ _
      rw [hU, hprod, gprod']
    exact (Units.isUnit U).mul_left_injective hh

/-- For odd conductor greater than one there is an exact modulus-12
dichotomy, not merely a Jacobi sign. -/
theorem cyclotomic_two_mod_twelve {n : ℕ} (hn : 1 < n) (ho : Odd n) [Decidable (Squarefree n)] :
    (cyclotomic n (ZMod 12)).eval 2 = if Squarefree n then 7 else 1 := by
  rw [eval_cyclotomic_eq_model ho]
  unfold model
  rw [ite_eq_right (by omega : n ≠ 1)]
  by_cases hf : Squarefree n
  · rw [ite_eq_left hf]
    have hmu := moebius_sq_eq_one_of_squarefree hf
    have hh : ArithmeticFunction.moebius n = 1 ∨ ArithmeticFunction.moebius n = -1 := by
      exact sq_eq_one_iff.mp hmu
    rcases hh with h | h <;> rw [h] <;> decide
  · rw [ite_eq_right hf, moebius_eq_zero_of_not_squarefree hf]
    rfl


private def SplitTwelve (x : ZMod 12) : Prop := x = 1 ∨ x = -1

private theorem split_mul {a b : ZMod 12} (ha : SplitTwelve a) (hb : SplitTwelve b) :
    SplitTwelve (a*b) := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;> unfold SplitTwelve <;> decide

private theorem split_pow {a : ZMod 12} (ha : SplitTwelve a) (k : ℕ) :
    SplitTwelve (a^k) := by
  induction k with
  | zero => exact Or.inl (pow_zero a)
  | succ k ih => rw [pow_succ]; exact split_mul ih ha

private theorem not_split_seven : ¬ SplitTwelve (7 : ZMod 12) := by
  unfold SplitTwelve
  decide

private theorem prime_non_split_twelve {C : ℕ} (hC : C % 12 = 7) :
    ∃ p, p.Prime ∧ p ∣ C ∧ (p % 12 = 5 ∨ p % 12 = 7) := by
  classical
  by_contra! hn
  have hC0 : C ≠ 0 := by omega
  have hfac : (∏ p ∈ C.primeFactors, (p : ZMod 12) ^ C.factorization p) =
      (C : ZMod 12) := by
    simp only [← Nat.cast_pow, ← Nat.cast_prod]
    exact congrArg (fun x : ℕ ↦ (x : ZMod 12)) (Nat.prod_primeFactors_pow_factorization hC0).symm
  have H (p : ℕ) (hp : p ∈ C.primeFactors) : SplitTwelve (p : ZMod 12) := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have h₂ : p % 2 = 1 := by
      apply hprime.mod_two_eq_one_iff_ne_two.mpr
      intro he
      rw [he] at hdvd
      have h := Nat.mod_eq_zero_of_dvd hdvd
      omega
    have h₃ : p % 3 ≠ 0 := by
      intro h
      have hh := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hprime).mp
        (Nat.dvd_of_mod_eq_zero h)
      rw [← hh] at hdvd
      have hh' := Nat.mod_eq_zero_of_dvd hdvd
      omega
    have hex := hn p hprime hdvd
    have he : p % 12 = 1 ∨ p % 12 = 11 := by omega
    rcases he with he | he
    · exact Or.inl ((ZMod.natCast_eq_natCast_iff' _ 1 12).mpr (by simpa using he))
    · exact Or.inr ((ZMod.natCast_eq_natCast_iff' _ 11 12).mpr (by simpa using he))
  have hprod : SplitTwelve (C : ZMod 12) := by
    rw [← hfac]
    exact Finset.prod_induction _ SplitTwelve (fun _ _ ↦ split_mul) (Or.inl rfl)
      (fun p hp ↦ split_pow (H p hp) _)
  have h7 : (C : ZMod 12) = 7 := (ZMod.natCast_eq_natCast_iff' _ 7 12).mpr (by simpa using hC)
  rw [h7] at hprod
  exact not_split_seven hprod

/-- The integer value of the cyclotomic polynomial at 2. -/
noncomputable def level (d : ℕ) : ℕ := ((cyclotomic d ℤ).eval 2).natAbs

theorem factor_of_negative_level {d : ℕ} (hd : 1 < d) (ho : Odd d) (hf : Squarefree d) :
    ∃ p, p.Prime ∧ p ∣ level d ∧ (p % 12 = 5 ∨ p % 12 = 7) := by
  classical
  have he : ((level d : ℕ) : ℤ) = (cyclotomic d ℤ).eval 2 :=
    Int.natAbs_of_nonneg (cyclotomic_pos' d (by decide : (1 : ℤ) < 2)).le
  have hres := cyclotomic_two_mod_twelve hd ho
  rw [ite_eq_left hf] at hres
  have hv : (level d : ZMod 12) = 7 := by
    rw [← Int.cast_natCast, he]
    -- The polynomial map commutes with the evaluation.
    have hmap : (Int.castRingHom (ZMod 12)) ((cyclotomic d ℤ).eval 2) =
        ((cyclotomic d ℤ).map (Int.castRingHom (ZMod 12))).eval 2 := by
      change _ = ((cyclotomic d ℤ).map (Int.castRingHom (ZMod 12))).eval
        ((Int.castRingHom (ZMod 12)) 2)
      rw [eval_map, eval₂_hom]
    rw [map_cyclotomic] at hmap
    exact hmap.trans hres
  apply prime_non_split_twelve
  have h := (ZMod.natCast_eq_natCast_iff' _ 7 12).mp hv
  simpa using h

theorem order_of_two_at_level_factor {d p : ℕ} (hd : 1 < d) (hp : p.Prime)
    (hpd : p ∣ level d) :
    orderOf (2 : ZMod p) = ordCompl[p] d := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hd0 : d ≠ 0 := by omega
  have hcd : ¬ p ∣ ordCompl[p] d := Nat.not_dvd_ordCompl hp hd0
  let _ : NeZero ((ordCompl[p] d : ℕ) : ZMod p) :=
    ⟨fun h ↦ hcd ((ZMod.natCast_eq_zero_iff _ _).mp h)⟩
  have hroot : (cyclotomic d (ZMod p)).IsRoot (2 : ZMod p) := by
    have hz : (p : ℤ) ∣ (((cyclotomic d ℤ).eval 2).natAbs : ℤ) := by exact_mod_cast hpd
    have h := Int.dvd_natAbs.mp hz
    rw [IsRoot.def, ← map_cyclotomic_int d (ZMod p)]
    have he : (2 : ZMod p) = (Int.castRingHom (ZMod p)) (2 : ℤ) := by
      simp
    rw [he]
    rw [eval_map, eval₂_hom]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  have hsplit : p ^ d.factorization p * ordCompl[p] d = d :=
    Nat.ordProj_mul_ordCompl_eq_self d p
  have hroot' : (cyclotomic (p ^ d.factorization p * ordCompl[p] d) (ZMod p)).IsRoot (2 : ZMod p) :=
    hsplit.symm ▸ hroot
  exact ((isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mp hroot').eq_orderOf).symm

/-- If the bad-factor equation is ruled out, a negative-character prime
has full multiplicative order d. The nonprimitive obstruction is explicit. -/
theorem exists_primitive_or_exception {d : ℕ} (hd : 1 < d) (ho : Odd d) (hf : Squarefree d) :
    ∃ p, p.Prime ∧ (p % 12 = 5 ∨ p % 12 = 7) ∧ p ∣ level d ∧
      (orderOf (2 : ZMod p) = d ∨ (p ∣ d ∧ d = p * orderOf (2 : ZMod p))) := by
  obtain ⟨p,hp,hpd,hchar⟩ := factor_of_negative_level hd ho hf
  have hOrd := order_of_two_at_level_factor hd hp hpd
  refine ⟨p, hp, hchar, hpd, ?_⟩
  by_cases h : p ∣ d
  · right
    refine ⟨h, ?_⟩
    have hs : p ^ d.factorization p * ordCompl[p] d = d :=
      Nat.ordProj_mul_ordCompl_eq_self d p
    have hF := Nat.factorization_eq_one_of_squarefree hf hp h
    change p ^ d.factorization p * (d / p ^ d.factorization p) = d at hs
    change orderOf (2 : ZMod p) = d / p ^ d.factorization p at hOrd
    rw [hF, pow_one] at hs hOrd
    exact hs.symm.trans (congrArg (p * ·) hOrd.symm)
  · left
    exact hOrd.trans ((Nat.ordCompl_eq_self_iff_zero_or_not_dvd d hp).mpr (Or.inr h))


private theorem other_prime_lt_of_exception {d p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp₂ : p ≠ 2) (hpq : q ≠ p) (hqd : q ∣ d)
    (hd : d = p * orderOf (2 : ZMod p)) : q < p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by rfl, ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun h ↦ hp₂ ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)
  rw [hd] at hqd
  rcases hq.dvd_mul.mp hqd with hn | hor
  · exact (hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hn)).elim
  · have hh := hor.trans (ZMod.orderOf_dvd_card_sub_one htwo)
    have ht := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hh
    omega

/-- The imprimitive prime in the squarefree level is necessarily unique. -/
theorem exceptional_index_unique {d p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp₂ : p ≠ 2) (hq₂ : q ≠ 2)
    (hP : d = p * orderOf (2 : ZMod p)) (hQ : d = q * orderOf (2 : ZMod q)) :
    p = q := by
  by_contra h
  have hqd : q ∣ d := ⟨_, hQ⟩
  have hpd : p ∣ d := ⟨_, hP⟩
  exact (lt_asymm (other_prime_lt_of_exception hp hq hp₂ (Ne.symm h) hqd hP))
    (other_prime_lt_of_exception hq hp hq₂ h hpd hQ)

/-- Excluding one explicit bad index makes the detector primitive. -/
theorem exists_primitive_of_no_exception {d : ℕ} (hd : 1 < d) (ho : Odd d) (hf : Squarefree d)
    (h : ∀ p, p.Prime → (p % 12 = 5 ∨ p % 12 = 7) →
      d ≠ p * orderOf (2 : ZMod p)) :
    ∃ p, p.Prime ∧ (p % 12 = 5 ∨ p % 12 = 7) ∧ p ∣ level d ∧
      orderOf (2 : ZMod p) = d := by
  obtain ⟨p,hp,hc,hlev,he⟩ := exists_primitive_or_exception hd ho hf
  exact ⟨p,hp,hc,hlev,he.resolve_right (fun h' ↦ h p hp hc h'.2)⟩


private local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private theorem legendre_three_residue_one : legendreSym 3 1 = 1 :=
  (legendreSym.eq_one_iff 3 (by decide : (1 : ZMod 3) ≠ 0)).mpr ⟨1, by simp⟩

private theorem legendre_three_residue_two : legendreSym 3 2 = -1 :=
  (legendreSym.eq_neg_one_iff 3).mpr (by decide : ¬ IsSquare (2 : ZMod 3))

theorem three_nonsquare_of_negative_class {p : ℕ} [Fact p.Prime]
    (h : p % 12 = 5 ∨ p % 12 = 7) :
    ¬ IsSquare (3 : ZMod p) := by
  have hsym : legendreSym p 3 = -1 := by
    rcases h with h | h
    · have h4 : p % 4 = 1 := by omega
      have h3 : (p : ℤ) % 3 = 2 := by omega
      have H := legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 3)
        h4 (by decide)
      rw [legendreSym.mod 3 (p : ℤ)] at H
      simp only [Nat.cast_ofNat] at H
      rw [h3, legendre_three_residue_two] at H
      exact H.symm
    · have h4 : p % 4 = 3 := by omega
      have h3 : (p : ℤ) % 3 = 1 := by omega
      have H := legendreSym.quadratic_reciprocity_three_mod_four (p := p) (q := 3)
        h4 (by decide)
      rw [legendreSym.mod 3 (p : ℤ)] at H
      simp only [Nat.cast_ofNat] at H
      rw [h3, legendre_three_residue_one] at H
      omega
  simpa only [Nat.cast_ofNat] using (legendreSym.eq_neg_one_iff' p (a := 3)).mp hsym

theorem two_over_three_nonsquare {p d : ℕ} [Fact p.Prime]
    (hc : p % 12 = 5 ∨ p % 12 = 7) (hord : orderOf (2 : ZMod p) = d) (hodd : Odd d) :
    ¬ IsSquare ((2 : ZMod p) / 3) := by
  have hP : p.Prime := Fact.out
  have htwo : (2 : ZMod p) ≠ 0 := by
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by rfl, ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun h ↦ (by omega : p ≠ 2) ((Nat.prime_dvd_prime_iff_eq hP (by decide)).mp h)
  have hthree : (3 : ZMod p) ≠ 0 := by
    rw [show (3 : ZMod p) = ((3 : ℕ) : ZMod p) by rfl, ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun h ↦ (by omega : p ≠ 3) ((Nat.prime_dvd_prime_iff_eq hP (by decide)).mp h)
  have hPow : (2 : ZMod p) ^ d = 1 := hord ▸ pow_orderOf_eq_one (2 : ZMod p)
  obtain ⟨k,hk⟩ := hodd
  have hSq : IsSquare (2 : ZMod p) := by
    refine ⟨(2 : ZMod p) ^ (k+1), ?_⟩
    rw [← pow_add, show k+1+(k+1) = d+1 by omega, pow_succ, hPow, one_mul]
  intro hf
  have hd : (2 : ZMod p) / ((2 : ZMod p) / 3) = 3 := by field_simp
  exact three_nonsquare_of_negative_class hc (hd ▸ hSq.div hf)

private theorem exceptional_index_ne_minFac {s d p : ℕ}
    (hs : d ∣ s) (hp : p.Prime) (hp₂ : p ≠ 2)
    (he : d = p * orderOf (2 : ZMod p)) :
    p ≠ s.minFac := by
  let _ : Fact p.Prime := ⟨hp⟩
  let k := orderOf (2 : ZMod p)
  have htwo : (2 : ZMod p) ≠ 0 := by
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by rfl, ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun h ↦ hp₂ ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)
  have hdiv : k ∣ p-1 := ZMod.orderOf_dvd_card_sub_one htwo
  have hpos := Nat.sub_pos_of_lt hp.one_lt
  have hk0 : 0 < k := Nat.pos_of_dvd_of_pos hdiv hpos
  have hk1 : k ≠ 1 := by
    intro hh
    have hp2 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp₂)
    have he : ((2 : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      simpa only [Nat.cast_ofNat, Nat.cast_one] using (orderOf_eq_one_iff.mp hh)
    have heq := (ZMod.natCast_eq_natCast_iff' 2 1 p).mp he
    rw [Nat.mod_eq_of_lt hp2, Nat.mod_eq_of_lt (by omega : 1 < p)] at heq
    omega
  have hq := Nat.minFac_prime hk1
  have hqd : k.minFac ∣ d := by
    rw [he]
    exact dvd_mul_of_dvd_right (Nat.minFac_dvd _) _
  have hklt : k < p := by
    have h := Nat.le_of_dvd hpos hdiv
    omega
  have hqt : k.minFac < p := (Nat.le_of_dvd hk0 (Nat.minFac_dvd _)).trans_lt hklt
  have hmin : s.minFac ≤ k.minFac := Nat.minFac_le_of_dvd hq.two_le (hqd.trans hs)
  omega

/-- Only these primes can remove a squarefree index from the guaranteed supply. -/
noncomputable def exceptionalPrimes (s : ℕ) : Finset ℕ := by
  classical
  exact (s.primeFactors.erase s.minFac).filter fun p ↦
    (p % 12 = 5 ∨ p % 12 = 7) ∧ Squarefree (p * orderOf (2 : ZMod p)) ∧
      p * orderOf (2 : ZMod p) ∣ s

/-- Every squarefree divisor greater than 1 supplies a different candidate,
apart from the explicitly filtered, potentially exceptional indices. -/
theorem many_distinct_primitive_detectors_refined {s : ℕ} (hs : 1 < s) (hOdd : Odd s) :
    ∃ P : Finset ℕ, (2 ^ s.primeFactors.card - 1) - (exceptionalPrimes s).card ≤ P.card ∧
      ∀ p ∈ P, p.Prime ∧ 1 < orderOf (2 : ZMod p) ∧
        Squarefree (orderOf (2 : ZMod p)) ∧
        orderOf (2 : ZMod p) ∣ s ∧ (p % 12 = 5 ∨ p % 12 = 7) := by
  classical
  let F := s.primeFactors
  let f (T : Finset ℕ) := ∏ p ∈ T, p
  let L := (F.powerset.image f).erase 1
  let B := (exceptionalPrimes s).image (fun p ↦ p * orderOf (2 : ZMod p))
  let G := L \ B
  have hs0 : s ≠ 0 := by omega
  have hpr (T : Finset ℕ) (hT : T ∈ F.powerset) :
      (f T).primeFactors = T :=
    Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors ((Finset.mem_powerset.mp hT) hp)
  have hinj : Set.InjOn f (↑F.powerset : Set (Finset ℕ)) := by
    intro T hT U hU he
    change T ∈ F.powerset at hT
    change U ∈ F.powerset at hU
    rw [← hpr T hT, ← hpr U hU, he]
  have h1 : 1 ∈ F.powerset.image f :=
    Finset.mem_image.mpr ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _), by simp [f]⟩
  have hL : L.card = 2 ^ F.card - 1 := by
    unfold L
    rw [Finset.card_erase_of_mem h1, Finset.card_image_of_injOn hinj, Finset.card_powerset]
  have hB : B.card ≤ (exceptionalPrimes s).card := Finset.card_image_le
  have hG : (2 ^ F.card - 1) - (exceptionalPrimes s).card ≤ G.card := by
    have hI : (B ∩ L).card ≤ B.card := Finset.card_le_card Finset.inter_subset_left
    change _ ≤ (L \ B).card
    rw [Finset.card_sdiff]
    omega
  have hgood (d : ℕ) (hm : d ∈ G) :
      ∃ p, p.Prime ∧ 1 < d ∧ Squarefree d ∧ d ∣ s ∧ (p % 12 = 5 ∨ p % 12 = 7) ∧
        orderOf (2 : ZMod p) = d := by
    obtain ⟨hmL,hmB⟩ := Finset.mem_sdiff.mp hm
    obtain ⟨h1d,himg⟩ := Finset.mem_erase.mp hmL
    obtain ⟨T,hT,hTd⟩ := Finset.mem_image.mp himg
    have hdvd : d ∣ s := by
      rw [← hTd]
      exact (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp hT)).trans
        s.prod_primeFactors_dvd
    have hd0 : d ≠ 0 := fun h ↦ hs0 (h ▸ hdvd |> Nat.zero_dvd.mp)
    have hd1 : 1 < d := by omega
    have ho : Odd d := by
      obtain ⟨z,hz⟩ := hdvd
      exact (Nat.odd_mul.mp (show Odd (d*z) by rw [←hz]; exact hOdd)).1
    have hsf : Squarefree d := by
      rw [← hTd, ← hpr T hT] at ⊢
      exact Nat.squarefree_prod_primeFactors (f T)
    obtain ⟨p,hp,hc,_,hOrd⟩ := exists_primitive_of_no_exception hd1 ho hsf (by
      intro p hp hc he
      have hps : p ∣ s := (show p ∣ d from ⟨_,he⟩).trans hdvd
      have hpF : p ∈ F := Nat.mem_primeFactors.mpr ⟨hp,hps,hs0⟩
      have hp₂ : p ≠ 2 := by omega
      have hn := exceptional_index_ne_minFac hdvd hp hp₂ he
      have hb : p ∈ exceptionalPrimes s :=
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hn,hpF⟩, hc, he ▸ hsf, he ▸ hdvd⟩
      exact hmB (Finset.mem_image.mpr ⟨p, hb, he.symm⟩))
    exact ⟨p,hp,hd1,hsf,hdvd,hc,hOrd⟩
  let w (d : ℕ) := if h : d ∈ G then Classical.choose (hgood d h) else 0
  have hW (d : ℕ) (hm : d ∈ G) :
      (w d).Prime ∧ 1 < d ∧ Squarefree d ∧ d ∣ s ∧
        (w d % 12 = 5 ∨ w d % 12 = 7) ∧ orderOf (2 : ZMod (w d)) = d := by
    have he : w d = Classical.choose (hgood d hm) := by simp [w,hm]
    rw [he]
    exact Classical.choose_spec (hgood d hm)
  have hInj : Set.InjOn w (↑G : Set ℕ) := by
    intro d hd e he hEq
    change d ∈ G at hd
    change e ∈ G at he
    have hd' := (hW d hd).2.2.2.2.2
    have he' := (hW e he).2.2.2.2.2
    rw [hEq] at hd'
    exact hd'.symm.trans he'
  refine ⟨G.image w, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hInj]
    exact hG
  · intro p hp
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hp,hd1,hsf,hdv,hc,he⟩ := hW d hd
    exact ⟨hp,he.symm ▸ hd1,he.symm ▸ hsf,he.symm ▸ hdv,hc⟩

/-- In particular, k distinct prime factors guarantee 2^k-k different
negative-character exact-order detectors, before imposing a band. -/
theorem many_distinct_primitive_detectors {s : ℕ} (hs : 1 < s) (hOdd : Odd s) :
    ∃ P : Finset ℕ, 2 ^ s.primeFactors.card - s.primeFactors.card ≤ P.card ∧
      ∀ p ∈ P, p.Prime ∧ 1 < orderOf (2 : ZMod p) ∧
        Squarefree (orderOf (2 : ZMod p)) ∧
        orderOf (2 : ZMod p) ∣ s ∧ (p % 12 = 5 ∨ p % 12 = 7) := by
  classical
  obtain ⟨P, hP, hQ⟩ := many_distinct_primitive_detectors_refined hs hOdd
  have hmf : s.minFac ∈ s.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩
  have hc : 0 < s.primeFactors.card := Finset.card_pos.mpr ⟨_, hmf⟩
  have hb : (exceptionalPrimes s).card ≤ s.primeFactors.card - 1 := by
    unfold exceptionalPrimes
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_erase_of_mem hmf)
  exact ⟨P, by omega, hQ⟩

/-- The detector supply is exactly the arithmetic input to the Mersenne
band-two criterion, except that the degree/probe band inequality is not asserted. -/
theorem many_mersenne_inputs {s : ℕ} (hs : 1 < s) (ho : Odd s) :
    ∃ P : Finset ℕ, 2 ^ s.primeFactors.card - s.primeFactors.card ≤ P.card ∧
      ∀ p ∈ P, p.Prime ∧ 5 ≤ p ∧
        ∃ d : ℕ, 1 < d ∧ Odd d ∧ d ∣ s ∧ ¬ p ∣ d ∧ (2 : ZMod p)^d = 1 ∧
          ¬ IsSquare ((2 : ZMod p) * (3 : ZMod p)⁻¹) := by
  obtain ⟨P,hP,hPw⟩ := many_distinct_primitive_detectors hs ho
  refine ⟨P,hP,?_⟩
  intro p hp
  obtain ⟨hp', hd, _, hds, hc⟩ := hPw p hp
  let _ : Fact p.Prime := ⟨hp'⟩
  let d := orderOf (2 : ZMod p)
  have hp5 : 5 ≤ p := by omega
  have hdOdd : Odd d := by
    obtain ⟨r,hr⟩ := hds
    exact (Nat.odd_mul.mp (show Odd (d*r) by rw [←hr]; exact ho)).1
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by rfl, ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun h ↦ (by omega : p ≠ 2) ((Nat.prime_dvd_prime_iff_eq hp' (by decide)).mp h)
  have hdp : d < p := by
    have h := Nat.le_of_dvd (Nat.sub_pos_of_lt hp'.one_lt) (ZMod.orderOf_dvd_card_sub_one h2)
    omega
  have hnd : ¬ p ∣ d := by
    intro h
    exact (not_le_of_gt hdp) (Nat.le_of_dvd (by omega) h)
  exact ⟨hp',hp5,d,hd,hdOdd,hds,hnd,pow_orderOf_eq_one _,by
    simpa only [div_eq_mul_inv] using two_over_three_nonsquare hc (p := p) rfl hdOdd⟩

end Yamamura.Research.PrimitiveMersenneAvailability
