import Yamamura.Research.PrimitiveMersenneAvailability

set_option autoImplicit false

namespace Yamamura.Research.EvenMersenneAvailability

open Polynomial Finset ArithmeticFunction
open PrimitiveMersenneAvailability
open scoped ArithmeticFunction.Moebius

private def signEight : (ZMod 8)ˣ := ⟨3,3,by decide,by decide⟩

private noncomputable def model (d : ℕ) : (ZMod 8)ˣ :=
  (if d = 1 then signEight else 1) *
    signEight ^ (if d = 1 then 0 else ArithmeticFunction.moebius d)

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
    (∏ d ∈ n.divisors, model d) = 1 := by
  have hmem : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
  unfold model
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', ite_eq_left hmem]
  have eq_pow (S : Finset ℕ) :
      (∏ d ∈ S, signEight ^ (if d = 1 then (0 : ℤ) else ArithmeticFunction.moebius d)) =
      signEight ^ (∑ d ∈ S, if d = 1 then (0 : ℤ) else ArithmeticFunction.moebius d) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert d S hm ih => rw [prod_insert hm, sum_insert hm, zpow_add, ih]
  rw [eq_pow, sum_model_exp hn, zpow_neg_one, mul_inv_cancel]

private theorem divisor_odd {d n : ℕ} (hn : Odd n) (hd : d ∣ n) : Odd d := by
  obtain ⟨k,hk⟩ := hd
  exact (Nat.odd_mul.mp (show Odd (d*k) by rw [←hk]; exact hn)).1

private theorem prod_even_cyclotomic_two {n : ℕ} (ho : Odd n) (hn : 1 < n) :
    (∏ d ∈ n.divisors, (cyclotomic (2*d) (ZMod 8)).eval 2) = 1 := by
  let f (d : ℕ) := (cyclotomic (2*d) (ZMod 8)).eval 2
  let g (d : ℕ) := (cyclotomic d (ZMod 8)).eval 2
  let h (d : ℕ) := (cyclotomic d (ZMod 8)).eval ((2 : ZMod 8)^2)
  have hmul (d : ℕ) (hd : d ∈ n.divisors) : f d * g d = h d := by
    have hdodd := divisor_odd ho (Nat.dvd_of_mem_divisors hd)
    have hdiv : ¬ 2 ∣ d := fun H ↦ (Nat.not_even_iff_odd.mpr hdodd) (even_iff_two_dvd.mpr H)
    have hh := congrArg (fun P : (ZMod 8)[X] ↦ P.eval 2)
      (cyclotomic_expand_eq_cyclotomic_mul (by decide : Nat.Prime 2) hdiv (ZMod 8))
    simp only [expand_eval, eval_mul] at hh
    simpa only [f,g,h,Nat.mul_comm 2 d] using hh.symm
  have hg : (∏ d ∈ n.divisors, g d) = (2 : ZMod 8)^n - 1 := by
    unfold g
    rw [← eval_prod, prod_cyclotomic_eq_X_pow_sub_one (by omega), eval_sub, eval_pow, eval_X, eval_one]
  have hh : (∏ d ∈ n.divisors, h d) = ((2 : ZMod 8)^2)^n - 1 := by
    unfold h
    rw [← eval_prod, prod_cyclotomic_eq_X_pow_sub_one (by omega), eval_sub, eval_pow, eval_X, eval_one]
  have hn3 : 3 ≤ n := by obtain ⟨k,hk⟩ := ho; omega
  have ht : (2 : ZMod 8)^n = 0 := by
    rw [show n = 3 + (n-3) by omega, pow_add, show (2 : ZMod 8)^3 = 0 by decide, zero_mul]
  have hs : ((2 : ZMod 8)^2)^n = 0 := by rw [←pow_mul, Nat.mul_comm, pow_mul, ht, zero_pow (by decide)]
  have he : (∏ d ∈ n.divisors, f d) * (-1 : ZMod 8) = -1 := calc
    _ = (∏ d ∈ n.divisors, f d) * ∏ d ∈ n.divisors, g d := by rw [hg, ht, zero_sub]
    _ = ∏ d ∈ n.divisors, h d := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl hmul
    _ = -1 := by rw [hh, hs, zero_sub]
  simpa using he

theorem cyclotomic_even_two_mod_eight {n : ℕ} (hn : 1 < n) (ho : Odd n)
    [Decidable (Squarefree n)] :
    (cyclotomic (2*n) (ZMod 8)).eval 2 = if Squarefree n then 3 else 1 := by
  classical
  have heq (n : ℕ) (ho : Odd n) : (cyclotomic (2*n) (ZMod 8)).eval 2 = (model n : ZMod 8) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases h1 : n = 1
      · subst n
        simp [model,signEight,cyclotomic_two]; decide
      have hnpos : 0 < n := by obtain ⟨a,ha⟩ := ho; omega
      have hn1 : 1 < n := by omega
      let f (d : ℕ) := (cyclotomic (2*d) (ZMod 8)).eval 2
      have hprod : (∏ d ∈ n.divisors, f d) = (1 : ZMod 8) := prod_even_cyclotomic_two ho hn1
      have gprod := congrArg (Units.coeHom (ZMod 8)) (prod_model_units hn1)
      have gprod' : (∏ d ∈ n.divisors, (model d : ZMod 8)) = 1 := by
        rw [map_prod] at gprod
        exact gprod
      have he (d : ℕ) (hd : d ∈ n.properDivisors) : f d = (model d : ZMod 8) :=
        ih d (Nat.mem_properDivisors.mp hd).2 (divisor_odd ho (Nat.mem_properDivisors.mp hd).1)
      rw [← Nat.cons_self_properDivisors hnpos.ne', Finset.prod_cons] at hprod gprod'
      rw [Finset.prod_congr rfl he] at hprod
      let U : (ZMod 8)ˣ := ∏ d ∈ n.properDivisors, model d
      have hU : (U : ZMod 8) = ∏ d ∈ n.properDivisors, (model d : ZMod 8) :=
        map_prod (Units.coeHom (ZMod 8)) _ _
      have hh : f n * (U : ZMod 8) = (model n : ZMod 8) * (U : ZMod 8) := by rw [hU,hprod,gprod']
      exact (Units.isUnit U).mul_left_injective hh
  rw [heq n ho]
  unfold model
  simp only [ite_eq_right (by omega : n ≠ 1), one_mul]
  by_cases h : Squarefree n
  · rw [ite_eq_left h]
    rcases sq_eq_one_iff.mp (moebius_sq_eq_one_of_squarefree h) with hμ | hμ <;> rw [hμ] <;> decide
  · rw [ite_eq_right h, moebius_eq_zero_of_not_squarefree h]
    rfl

private def SplitEight (x : ZMod 8) : Prop := x = 1 ∨ x = -1

private theorem split_mul {a b : ZMod 8} (ha : SplitEight a) (hb : SplitEight b) :
    SplitEight (a*b) := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;> unfold SplitEight <;> decide

private theorem split_pow {a : ZMod 8} (ha : SplitEight a) (k : ℕ) :
    SplitEight (a^k) := by
  induction k with
  | zero => exact Or.inl (pow_zero a)
  | succ k ih => rw [pow_succ]; exact split_mul ih ha

private theorem not_split_three : ¬ SplitEight (3 : ZMod 8) := by unfold SplitEight; decide

private theorem prime_non_split_eight {C : ℕ} (hC : C % 8 = 3) :
    ∃ p, p.Prime ∧ p ∣ C ∧ (p % 8 = 3 ∨ p % 8 = 5) := by
  classical
  by_contra! hn
  have hC0 : C ≠ 0 := by omega
  have hfac : (∏ p ∈ C.primeFactors, (p : ZMod 8) ^ C.factorization p) = (C : ZMod 8) := by
    simp only [← Nat.cast_pow, ← Nat.cast_prod]
    exact congrArg (fun x : ℕ ↦ (x : ZMod 8)) (Nat.prod_primeFactors_pow_factorization hC0).symm
  have H (p : ℕ) (hp : p ∈ C.primeFactors) : SplitEight (p : ZMod 8) := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have h₂ : p % 2 = 1 := by
      apply hprime.mod_two_eq_one_iff_ne_two.mpr
      intro he
      rw [he] at hdvd
      have h := Nat.mod_eq_zero_of_dvd hdvd
      omega
    have hex := hn p hprime hdvd
    have he : p % 8 = 1 ∨ p % 8 = 7 := by omega
    rcases he with he | he
    · exact Or.inl ((ZMod.natCast_eq_natCast_iff' _ 1 8).mpr (by simpa using he))
    · exact Or.inr ((ZMod.natCast_eq_natCast_iff' _ 7 8).mpr (by simpa using he))
  have hf : SplitEight (C : ZMod 8) := by
    rw [← hfac]
    exact Finset.prod_induction _ SplitEight (fun _ _ ↦ split_mul) (Or.inl rfl)
      (fun p hp ↦ split_pow (H p hp) _)
  have h3 : (C : ZMod 8) = 3 := (ZMod.natCast_eq_natCast_iff' _ 3 8).mpr (by simpa using hC)
  rw [h3] at hf
  exact not_split_three hf

theorem even_level_negative_factor {d : ℕ} (hd : 1 < d) (ho : Odd d) (hf : Squarefree d) :
    ∃ p, p.Prime ∧ p ∣ level (2*d) ∧ (p % 8 = 3 ∨ p % 8 = 5) := by
  classical
  have he : ((level (2*d) : ℕ) : ℤ) = (cyclotomic (2*d) ℤ).eval 2 :=
    Int.natAbs_of_nonneg (cyclotomic_pos' (2*d) (by decide : (1 : ℤ) < 2)).le
  have hres := cyclotomic_even_two_mod_eight hd ho
  rw [ite_eq_left hf] at hres
  have hv : (level (2*d) : ZMod 8) = 3 := by
    rw [← Int.cast_natCast,he]
    have hmap : (Int.castRingHom (ZMod 8)) ((cyclotomic (2*d) ℤ).eval 2) =
        ((cyclotomic (2*d) ℤ).map (Int.castRingHom (ZMod 8))).eval 2 := by
      change _ = ((cyclotomic (2*d) ℤ).map (Int.castRingHom (ZMod 8))).eval
        ((Int.castRingHom (ZMod 8)) 2)
      rw [eval_map, eval₂_hom]
    rw [map_cyclotomic] at hmap
    exact hmap.trans hres
  apply prime_non_split_eight
  simpa using (ZMod.natCast_eq_natCast_iff' _ 3 8).mp hv

private theorem odd_order_half_of_not_four_dvd {p k : ℕ}
    (hP : p % 8 = 5) (hkp : k ∣ p-1) (hk4 : ¬4 ∣ k) : k ∣ p/2 := by
  obtain ⟨a,ha⟩ := hkp
  have h4p : 4 ∣ p-1 := Nat.dvd_of_mod_eq_zero (by omega)
  have ha2 : 2 ∣ a := by
    by_contra ha2
    have hao : Odd a := Nat.not_even_iff_odd.mp (fun h ↦ ha2 (even_iff_two_dvd.mp h))
    have hc : (4 : ℕ).Coprime a :=
      (Nat.coprime_pow_left_iff (by decide : 0 < (2 : ℕ)) 2 a).mpr hao.coprime_two_left
    exact hk4 (hc.dvd_of_dvd_mul_right (ha ▸ h4p))
  obtain ⟨j,hj⟩ := ha2
  refine ⟨j,?_⟩
  rw [hj, show k*(2*j) = 2*(k*j) by ring] at ha
  omega

private theorem negative_factor_three_mod_eight {p d : ℕ} [Fact p.Prime]
    (hd : 1 < d) (ho : Odd d) (hpd : p ∣ level (2*d))
    (h : p % 8 = 3 ∨ p % 8 = 5) : p % 8 = 3 := by
  rcases h with H | H
  · exact H
  exfalso
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  let _ : Fact (2 < p) := ⟨by omega⟩
  have hOrd := order_of_two_at_level_factor (d:=2*d) (by omega) hp hpd
  have htwo : (2 : ZMod p) ≠ 0 := by
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by rfl, ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)
  have hdiv := ZMod.orderOf_dvd_card_sub_one htwo
  have h4 : ¬ 4 ∣ orderOf (2 : ZMod p) := by
    intro h4
    have h' := Nat.mod_eq_zero_of_dvd (h4.trans (hOrd ▸ Nat.ordCompl_dvd (2*d) p))
    obtain ⟨j,hj⟩ := ho
    omega
  have he := odd_order_half_of_not_four_dvd H hdiv h4
  have hpow := orderOf_dvd_iff_pow_eq_one.mp he
  have hsym : legendreSym p 2 = -1 := by
    apply (legendreSym.eq_neg_one_iff' p (a:=2)).mpr
    intro hs
    have T := (ZMod.exists_sq_eq_two_iff hp2).mp hs
    omega
  have ht := legendreSym.eq_pow p 2
  apply ZMod.neg_one_ne_one (n:=p)
  simpa only [hsym, Int.cast_neg, Int.cast_one, Int.cast_ofNat, hpow] using ht

/-- Squarefree odd indices supported on primes 1 modulo 4 always yield
a negative-character primitive factor, with no imprimitive exception. -/
theorem exists_primitive_even {d : ℕ} (hd : 1 < d) (ho : Odd d) (hf : Squarefree d)
    (hr : ∀ p, p.Prime → p ∣ d → p % 4 = 1) :
    ∃ p, p.Prime ∧ p % 8 = 3 ∧ p ∣ level (2*d) ∧ orderOf (2 : ZMod p) = 2*d := by
  obtain ⟨p,hp,hpd,hc⟩ := even_level_negative_factor hd ho hf
  let _ : Fact p.Prime := ⟨hp⟩
  have hc3 := negative_factor_three_mod_eight hd ho hpd hc
  have hnd : ¬ p ∣ 2*d := by
    intro h
    rcases hp.dvd_mul.mp h with h | h
    · have h2 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h
      omega
    · have h4 := hr p hp h
      omega
  have hOrder := order_of_two_at_level_factor (by omega : 1 < 2*d) hp hpd
  exact ⟨p,hp,hc3,hpd,hOrder.trans
    ((Nat.ordCompl_eq_self_iff_zero_or_not_dvd (2*d) hp).mpr (Or.inr hnd))⟩

theorem many_even_detectors {m : ℕ} (hm : 1 < m) (hOdd : Odd m)
    (hprime : ∀ p, p.Prime → p ∣ m → p % 4 = 1) :
    ∃ P : Finset ℕ, 2^m.primeFactors.card - 1 ≤ P.card ∧
      ∀ p ∈ P, p.Prime ∧ p % 8 = 3 ∧
        ∃ d, Squarefree d ∧ 1 < d ∧ d ∣ m ∧ orderOf (2 : ZMod p) = 2*d := by
  classical
  let F := m.primeFactors
  let f (T : Finset ℕ) := ∏ p ∈ T, p
  let L := (F.powerset.image f).erase 1
  have hm0 : m ≠ 0 := by omega
  have hpr (T : Finset ℕ) (hT : T ∈ F.powerset) : (f T).primeFactors = T :=
    Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors ((Finset.mem_powerset.mp hT) hp)
  have hinj : Set.InjOn f (↑F.powerset : Set (Finset ℕ)) := by
    intro T hT U hU he
    change T ∈ F.powerset at hT
    change U ∈ F.powerset at hU
    rw [← hpr T hT, ← hpr U hU, he]
  have h1 : 1 ∈ F.powerset.image f :=
    Finset.mem_image.mpr ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _), by simp [f]⟩
  have hL : L.card = 2^F.card-1 := by
    unfold L
    rw [Finset.card_erase_of_mem h1, Finset.card_image_of_injOn hinj, Finset.card_powerset]
  have hgood (d : ℕ) (hd : d ∈ L) :
      ∃ p, p.Prime ∧ p % 8 = 3 ∧
        Squarefree d ∧ 1 < d ∧ d ∣ m ∧ orderOf (2 : ZMod p) = 2*d := by
    obtain ⟨h1d,himg⟩ := Finset.mem_erase.mp hd
    obtain ⟨T,hT,hTd⟩ := Finset.mem_image.mp himg
    have hdvd : d ∣ m := by
      rw [← hTd]
      exact (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp hT)).trans
        m.prod_primeFactors_dvd
    have hd0 : d ≠ 0 := fun h ↦ hm0 (h ▸ hdvd |> Nat.zero_dvd.mp)
    have hd1 : 1 < d := by omega
    have hsf : Squarefree d := by
      rw [← hTd, ← hpr T hT]
      exact Nat.squarefree_prod_primeFactors (f T)
    obtain ⟨p,hp,hq,_,hO⟩ := exists_primitive_even hd1 (divisor_odd hOdd hdvd) hsf
      (fun p hp hd ↦ hprime p hp (hd.trans hdvd))
    exact ⟨p,hp,hq,hsf,hd1,hdvd,hO⟩
  let w (d : ℕ) := if h : d ∈ L then Classical.choose (hgood d h) else 0
  have hW (d : ℕ) (hd : d ∈ L) :
      (w d).Prime ∧ w d % 8 = 3 ∧
        Squarefree d ∧ 1 < d ∧ d ∣ m ∧ orderOf (2 : ZMod (w d)) = 2*d := by
    have he : w d = Classical.choose (hgood d hd) := by simp [w,hd]
    rw [he]
    exact Classical.choose_spec (hgood d hd)
  have hinj' : Set.InjOn w (↑L : Set ℕ) := by
    intro d hd e he heq
    change d ∈ L at hd
    change e ∈ L at he
    have hOd := (hW d hd).2.2.2.2.2
    have hOe := (hW e he).2.2.2.2.2
    rw [heq] at hOd
    omega
  refine ⟨L.image w, ?_,?_⟩
  · rw [Finset.card_image_of_injOn hinj', hL]
  · intro p hp
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hp,hp8,hsf,hd1,hdm,hOrd⟩ := hW d hd
    exact ⟨hp,hp8,d,hsf,hd1,hdm,hOrd⟩

theorem half_successor_of_odd_square {s : ℕ} (hs : 1 < s) (ho : Odd s) :
    let m := (s*s+1)/2
    1 < m ∧ Odd m ∧ s*s+1 = 2*m ∧ (∀ p, p.Prime → p ∣ m → p % 4 = 1) := by
  obtain ⟨j,hj⟩ := ho
  let m := (s*s+1)/2
  have hex : s*s+1 = 2*(2*(j*j+j)+1) := by rw [hj];ring
  have hm : m = 2*(j*j+j)+1 := by
    change (s*s+1)/2 = 2*(j*j+j)+1
    rw [hex]
    omega
  have hmOdd : Odd m := ⟨j*j+j,hm⟩
  have hm1 : 1 < m := by omega
  have hmEq : s*s+1 = 2*m := hex.trans (congrArg (2*·) hm.symm)
  refine ⟨hm1,hmOdd,hmEq,?_⟩
  intro p hp hd
  let _ : Fact p.Prime := ⟨hp⟩
  have hnp2 : p ≠ 2 := by
    intro he
    rw [he] at hd
    exact (Nat.not_even_iff_odd.mpr hmOdd) (even_iff_two_dvd.mpr hd)
  have hds : p ∣ s*s+1 := hmEq ▸ dvd_mul_of_dvd_right hd 2
  have hs0 := (ZMod.natCast_eq_zero_iff (s*s+1) p).mpr hds
  have hneg : IsSquare (-1 : ZMod p) := by
    push_cast at hs0
    exact ⟨(s : ZMod p), by linear_combination -hs0⟩
  have hnot := (ZMod.exists_sq_eq_neg_one_iff.mp hneg)
  have hon := hp.mod_two_eq_one_iff_ne_two.mpr hnp2
  omega

/-- Disjoint odd and even order pools for one prescribed odd square root. -/
theorem combined_candidate_count {s : ℕ} (hs : 1 < s) (ho : Odd s) :
    let m := (s*s+1)/2
    ∃ P : Finset ℕ,
      (2^s.primeFactors.card-1-(exceptionalPrimes s).card) +
        (2^m.primeFactors.card-1) ≤ P.card ∧
      ∀ p ∈ P, p.Prime ∧ (
        (p % 12 = 5 ∨ p % 12 = 7) ∧ 1 < orderOf (2 : ZMod p) ∧ orderOf (2 : ZMod p) ∣ s ∨
        p % 8 = 3 ∧ ∃ d, Squarefree d ∧ 1 < d ∧ d ∣ m ∧ orderOf (2 : ZMod p) = 2*d) := by
  classical
  let m := (s*s+1)/2
  obtain ⟨hm,hmOdd,_,hprime⟩ := half_successor_of_odd_square hs ho
  obtain ⟨P,hP,hPw⟩ := many_distinct_primitive_detectors_refined hs ho
  obtain ⟨Q,hQ,hQw⟩ := many_even_detectors hm hmOdd hprime
  have hd : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨_,_,_,hds,_⟩ := hPw p hp
    obtain ⟨_,_,d,_,_,_,he⟩ := hQw p hq
    have hond := divisor_odd ho hds
    rw [he, Nat.odd_mul] at hond
    exact (by decide : ¬Odd 2) hond.1
  refine ⟨P ∪ Q, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hd]
    exact Nat.add_le_add hP hQ
  · intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨hp',hord,_,hs',hc⟩ := hPw p hp
      exact ⟨hp',Or.inl ⟨hc,hord,hs'⟩⟩
    · obtain ⟨hp',hc,d,hd⟩ := hQw p hp
      exact ⟨hp',Or.inr ⟨hc,d,hd⟩⟩

/-- When an even-order probe is in band, the normalized geometric sum
used by #544 is exactly 1/2. The calculation permits p to divide s. -/
theorem plus_one_geom_residue {p s d : ℕ} [Fact p.Prime]
    (hp5 : 5 ≤ p) (hs : Odd s) (hOrder : orderOf (2 : ZMod p) = 2*d)
    (hDiv : 2*d ∣ s*s+1) :
    (∑ j ∈ Finset.range (ordCompl[p] s * ordCompl[p] s), (-2 : ZMod p)^j) =
      (2 : ZMod p)⁻¹ := by
  let t := ordCompl[p] s
  let N := t*t
  let n := s*s
  have hp : p.Prime := Fact.out
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by rfl, ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun h ↦ (by omega : p ≠ 2) ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)
  have h3 : (3 : ZMod p) ≠ 0 := by
    rw [show (3 : ZMod p) = ((3 : ℕ) : ZMod p) by rfl, ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun h ↦ (by omega : p ≠ 3) ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)
  have hNeg : (-2 : ZMod p) ≠ 1 := by
    intro H
    apply h3
    linear_combination -H
  have htodd : Odd t := divisor_odd hs (Nat.ordCompl_dvd s p)
  have hNodd : Odd N := htodd.mul htodd
  have hNP : ordCompl[p] n = N := Nat.ordCompl_mul _ _ _
  have hnp : p ^ n.factorization p * N = n := by
    rw [← hNP]
    exact Nat.ordProj_mul_ordCompl_eq_self n p
  have hex : (2 : ZMod p)^n = (2 : ZMod p)^N := calc
    _ = (2 : ZMod p)^(p ^ n.factorization p * N) :=
      congrArg (fun k : ℕ ↦ (2 : ZMod p)^k) hnp.symm
    _ = _ := by rw [pow_mul, ZMod.pow_card_pow]
  have h1p : (2 : ZMod p) ^ (n+1) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (hOrder.symm ▸ hDiv)
  have hi : (2 : ZMod p)^N = (2 : ZMod p)⁻¹ := by
    rw [pow_succ, hex] at h1p
    exact eq_inv_of_mul_eq_one_left h1p
  change (∑ j ∈ Finset.range N, (-2 : ZMod p)^j) = _
  rw [geom_sum_eq hNeg, hNodd.neg_pow, hi]
  have hne : (-2-1 : ZMod p) ≠ 0 := sub_ne_zero.mpr hNeg
  apply (div_eq_iff hne).mpr
  field_simp
  ring

theorem plus_one_geom_nonsquare {p s d : ℕ} [Fact p.Prime]
    (hp5 : 5 ≤ p) (hp8 : p % 8 = 3) (hs : Odd s)
    (hOrder : orderOf (2 : ZMod p) = 2*d) (hDiv : 2*d ∣ s*s+1) :
    ¬ IsSquare (∑ j ∈ Finset.range (ordCompl[p] s * ordCompl[p] s), (-2 : ZMod p)^j) := by
  rw [plus_one_geom_residue hp5 hs hOrder hDiv]
  intro h
  have ht := (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mp
    (by simpa only [inv_inv] using h.inv)
  omega

private def PredictedAt441 (p : ℕ) : Prop :=
  ((p % 12 = 5 ∨ p % 12 = 7) ∧ ((2^3)%p=1 ∨ (2^7)%p=1 ∨ (2^21)%p=1)) ∨
  (p % 8 = 3 ∧ ((2^26)%p=1 ∨ (2^34)%p=1 ∨ (2^442)%p=1))

private instance (p : ℕ) : Decidable (PredictedAt441 p) := by unfold PredictedAt441; infer_instance

set_option maxRecDepth 16384 in
set_option exponentiation.threshold 512 in
set_option maxHeartbeats 1000000 in
private theorem finite_no_441 :
    ∀ p : Fin 221, ∀ e : Fin 9, p.val.Prime → 1 ≤ e.val →
      2*p.val^e.val ≤ 441 → 441 < 3*p.val^e.val → ¬ PredictedAt441 p.val := by
  decide

private theorem pow_mod_of_order {p a : ℕ} (h : orderOf (2 : ZMod p) = a) (hp : 1 < p) :
    (2^a)%p = 1 := by
  have hw : (2 : ZMod p)^a = 1 := h ▸ pow_orderOf_eq_one (2 : ZMod p)
  have hw' : ((2^a : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hw
  exact ((ZMod.natCast_eq_natCast_iff' _ _ _).mp hw').trans (Nat.mod_eq_of_lt hp)

/-- Both restricted order-pool selectors fail at the strict-Q3 square 21².
This excludes the selectors only; unrestricted band two succeeds at p=13. -/
theorem no_two_pool_placement_at_441 {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hlo : 2*p^e ≤ 441) (hhi : 441 < 3*p^e) :
    ¬ (((p % 12 = 5 ∨ p % 12 = 7) ∧
          1 < orderOf (2 : ZMod p) ∧ orderOf (2 : ZMod p) ∣ 21) ∨
        (p % 8 = 3 ∧ ∃ d : ℕ, 1 < d ∧ d ∣ 221 ∧ orderOf (2 : ZMod p) = 2*d)) := by
  have hpe := Nat.le_self_pow (by omega : e ≠ 0) p
  have hpl : p < 221 := by omega
  have hel : e < 9 := by
    by_contra! H
    have hb : (2 : ℕ)^9 ≤ p^e :=
      (Nat.pow_le_pow_left hp.two_le 9).trans (Nat.pow_le_pow_right hp.pos H)
    norm_num at hb
    omega
  have hf := finite_no_441 ⟨p,hpl⟩ ⟨e,hel⟩ hp he hlo hhi
  intro H
  apply hf
  rcases H with ⟨hc,hO1,hOdiv⟩ | ⟨hc,d,hd1,hddiv,hOrd⟩
  · left
    refine ⟨hc,?_⟩
    have hm := Nat.mem_divisors.mpr ⟨hOdiv, by decide⟩
    rw [show (21 : ℕ).divisors = {1,3,7,21} by decide] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hm | hm | hm | hm
    · omega
    · exact Or.inl (pow_mod_of_order hm hp.one_lt)
    · exact Or.inr (Or.inl (pow_mod_of_order hm hp.one_lt))
    · exact Or.inr (Or.inr (pow_mod_of_order hm hp.one_lt))
  · right
    refine ⟨hc,?_⟩
    have hm := Nat.mem_divisors.mpr ⟨hddiv, by decide⟩
    rw [show (221 : ℕ).divisors = {1,13,17,221} by decide] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hm | hm | hm | hm
    · omega
    · subst d
      exact Or.inl (pow_mod_of_order hOrd hp.one_lt)
    · subst d
      exact Or.inr (Or.inl (pow_mod_of_order hOrd hp.one_lt))
    · subst d
      exact Or.inr (Or.inr (pow_mod_of_order hOrd hp.one_lt))

private local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

theorem unrestricted_residue_at_441 :
    6*2^8 < 4*441 ∧ 4*441 < 7*2^8 ∧ 2*13^2 ≤ 441 ∧ 441 < 3*13^2 ∧
      ¬ IsSquare (∑ j ∈ Finset.range 441, (-2 : ZMod 13)^j) := by
  refine ⟨by decide, by decide, by decide, by decide,?_⟩
  rw [geom_sum_eq (by decide : (-2 : ZMod 13) ≠ 1)]
  have hPow : (-2 : ZMod 13)^12 = 1 := by decide
  rw [show (441 : ℕ) = 9+12*36 by decide, pow_add, pow_mul, hPow, one_pow, mul_one]
  have hV : (((-2 : ZMod 13)^9-1)/(-2-1)) = 2 :=
    (div_eq_iff (by decide : (-2-1 : ZMod 13) ≠ 0)).mpr (by decide)
  rw [hV]
  decide

/-- When the complementary quotient is at most 4d, an even-order probe
can only use exponent one. Its multiplier is restricted by the exact band
window and by p=3 mod 8. -/
theorem even_order_quotient_placement {n d m p e : ℕ} [Fact p.Prime]
    (hd : 2 ≤ d) (hd4 : d % 4 = 1) (hm : m ≤ 4*d) (hn : n+1 = 2*d*m)
    (hp8 : p % 8 = 3) (hOrd : orderOf (2 : ZMod p) = 2*d)
    (he : 1 ≤ e) (hlo : 2*p^e ≤ n) (hhi : n < 3*p^e) :
    ∃ t : ℕ, p = 2*d*t+1 ∧ t % 4 = 1 ∧ 2*t < m ∧ m ≤ 3*t ∧ e = 1 := by
  have hp : p.Prime := Fact.out
  have hp₂ : (2 : ZMod p) ≠ 0 := by
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by rfl, ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun h ↦ (by omega : p ≠ 2) ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)
  have hdiv := ZMod.orderOf_dvd_card_sub_one hp₂
  rw [hOrd] at hdiv
  obtain ⟨t,ht⟩ := hdiv
  have hpt : p = 2*d*t+1 := by omega
  have ht1 : 1 ≤ t := by
    by_contra! h
    have H : t = 0 := by omega
    simp [H] at hpt
    exact hp.ne_one hpt
  have htMul : 2*d ≤ 2*d*t := by
    simpa only [mul_one] using Nat.mul_le_mul_left (2*d) ht1
  have hE : e = 1 := by
    by_contra hh
    have hpow : (2*d+1)^2 ≤ p^e :=
      (Nat.pow_le_pow_left (by omega : 2*d+1 ≤ p) 2).trans
        (Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ e))
    have hM := Nat.mul_le_mul_left (2*d) hm
    nlinarith
  have h4 : t % 4 = 1 := by
    have hpt' : p = 2*(d*t)+1 := by rw [hpt];ring
    have hAux : d*t % 4 = 1 := by omega
    rw [Nat.mul_mod, hd4, one_mul, Nat.mod_mod] at hAux
    exact hAux
  have hlow : 2*t < m := by
    by_contra! hh
    have hcomp := Nat.mul_le_mul_left (2*d) hh
    rw [hE,pow_one,hpt] at hlo
    nlinarith
  have hhigh : m ≤ 3*t := by
    by_contra! hh
    have hcomp := Nat.mul_le_mul_left (2*d) (by omega : 3*t+1 ≤ m)
    rw [hE,pow_one,hpt] at hhi
    nlinarith
  exact ⟨t,hpt,h4,hlow,hhigh,hE⟩

/-- Complementary quotients 1, 5, and 17 are uniformly unusable by the
even-order selector once the order parameter is at least five. -/
theorem bad_even_order_complementary_quotients {n d m p e : ℕ} [Fact p.Prime]
    (hd : 5 ≤ d) (hd4 : d % 4 = 1) (hm : m = 1 ∨ m = 5 ∨ m = 17)
    (hn : n+1 = 2*d*m) (hp8 : p % 8 = 3) (hOrd : orderOf (2 : ZMod p) = 2*d)
    (he : 1 ≤ e) (hlo : 2*p^e ≤ n) (hhi : n < 3*p^e) : False := by
  obtain ⟨t,_,h4,hlo',hhi',_⟩ :=
    even_order_quotient_placement (by omega) hd4 (by omega) hn hp8 hOrd he hlo hhi
  omega

/-- For roots divisible by 3, complementary quotient 13 is impossible:
the single admissible multiplier is 5 and its proposed probe is composite. -/
theorem bad_even_order_thirteen_of_three_dvd_root {s d p e : ℕ} [Fact p.Prime]
    (h₃ : 3 ∣ s) (hd : 5 ≤ d) (hd4 : d % 4 = 1) (hn : s*s+1 = 2*d*13)
    (hp8 : p % 8 = 3) (hOrd : orderOf (2 : ZMod p) = 2*d)
    (he : 1 ≤ e) (hlo : 2*p^e ≤ s*s) (hhi : s*s < 3*p^e) : False := by
  obtain ⟨t,ht,h4,hl,hh,_⟩ :=
    even_order_quotient_placement (by omega) hd4 (by omega) hn hp8 hOrd he hlo hhi
  have ht5 : t = 5 := by omega
  have hN3 : s*s % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h₃ _)
  rw [ht5, show 2*d*5=10*d by ring] at ht
  rw [show 2*d*13=26*d by ring] at hn
  have hP3 : p % 3 = 0 := by omega
  have hPrime : p.Prime := Fact.out
  have hp3 : p = 3 :=
    ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hPrime).mp
      (Nat.dvd_of_mod_eq_zero hP3)).symm
  omega

end Yamamura.Research.EvenMersenneAvailability
