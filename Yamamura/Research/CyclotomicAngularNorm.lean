import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.Tactic

/-! The high conductor layers in the angular part of a cyclotomic norm are 1.
This includes primes ramified in the original field, by passing to the tame conductor
at each rational prime rather than assuming it is unramified everywhere. -/

namespace Yamamura.Research.CyclotomicAngularNorm

open NumberField Ideal

variable {K : Type*} [Field K] [NumberField K]
variable {d : ℕ} [NeZero d] [IsCyclotomicExtension {d} ℚ K]

/-- Explicit inertia degree at any rational prime, including mixed ramification. -/
theorem inertia_eq_tame_order {p : ℕ} [Fact p.Prime]
    (P : Ideal (𝓞 K)) [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    P.inertiaDeg ℤ = orderOf (p : ZMod (ordCompl[p] d)) := by
  have hp : p.Prime := Fact.out
  have hfree := Nat.not_dvd_ordCompl hp (NeZero.ne d)
  have hd := Nat.ordProj_mul_ordCompl_eq_self d p
  by_cases he : d.factorization p = 0
  · have hd' : ordCompl[p] d = d := by simpa only [he, pow_zero, one_mul] using hd
    have hnd : ¬ p ∣ d := hd' ▸ hfree
    rw [IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd p K P hnd, hd']
  · obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero he
    have hn : d = p ^ (a + 1) * ordCompl[p] d := calc
      d = p ^ d.factorization p * ordCompl[p] d := hd.symm
      _ = _ := congrArg (fun i => p ^ i * ordCompl[p] d) ha
    exact IsCyclotomicExtension.Rat.inertiaDeg_eq d K P hn hfree

private theorem prime_ideal_norm_power (P : Ideal (𝓞 K)) (hP : Prime P) :
    ∃ p : ℕ, p.Prime ∧ P.LiesOver (Ideal.span {(p : ℤ)}) ∧
      P.absNorm = p ^ P.inertiaDeg ℤ := by
  have : P.IsPrime := Ideal.isPrime_of_prime hP
  have hmax : P.IsMaximal := (Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero
  obtain ⟨p, k, hk, hpP, hp, _⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hm : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime hpZ.ne_zero).mpr hpZ).isMaximal (by simpa using hpZ.ne_zero)
  have hOver : P.LiesOver (Ideal.span {(p : ℤ)}) :=
    ⟨hm.eq_of_le (fun h => hmax.ne_top (by simpa using h))
      (by
        rw [Ideal.span_singleton_le_iff_mem]
        simpa [Ideal.under_def] using hpP)⟩
  exact ⟨p, hp, hOver, (Ideal.pow_inertiaDeg p P).symm⟩

/-- Each rational prime exponent in the norm is divisible by the order of
the prime modulo the tame part of the conductor. -/
theorem ideal_norm_factorization_dvd {r : ℕ} (hr : r.Prime) (I : Ideal (𝓞 K)) :
    orderOf (r : ZMod (ordCompl[r] d)) ∣ I.absNorm.factorization r := by
  have : Fact r.Prime := ⟨hr⟩
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp
  | h₂ I hu =>
    obtain rfl : I = ⊤ := by simpa using hu
    simp
  | h₃ I P hI hP ih =>
    have : P.IsPrime := Ideal.isPrime_of_prime hP
    have hI' : I.absNorm ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)
    obtain ⟨p, hp, hOver, hNorm⟩ := prime_ideal_norm_power P hP
    rw [map_mul, Nat.factorization_mul (by simp [hNorm, hp.ne_zero]) hI',
      Finsupp.add_apply]
    refine dvd_add ?_ ih
    by_cases hp' : p = r
    · subst p
      have : P.LiesOver (Ideal.span {(r : ℤ)}) := hOver
      rw [hNorm, Nat.factorization_pow_self hr, inertia_eq_tame_order (d := d) (p := r) P]
    · have hh : ¬ r ∣ P.absNorm := fun ht => hp' ((Nat.prime_dvd_prime_iff_eq hr hp).mp
        (hr.dvd_of_dvd_pow (hNorm ▸ ht))).symm
      rw [Nat.factorization_eq_zero_of_not_dvd hh]
      exact dvd_zero _


/-- Prime-ideal factor norm, after removing the whole (q)-power factor. -/
theorem prime_ideal_angular {q b : ℕ} (hq : q.Prime) (hb : q ^ b ∣ d)
    (P : Ideal (𝓞 K)) (hP : Prime P) :
    ((ordCompl[q] (P.absNorm) : ℕ) : ZMod (q ^ b)) = 1 := by
  obtain ⟨p, hp, hOver, hNorm⟩ := prime_ideal_norm_power P hP
  have : P.IsPrime := Ideal.isPrime_of_prime hP
  have : Fact p.Prime := ⟨hp⟩
  have : P.LiesOver (Ideal.span {(p : ℤ)}) := hOver
  rw [hNorm]
  by_cases hpq : p = q
  · subst p
    rw [Nat.ordCompl_self_pow hq, Nat.cast_one]
  have hqpd : ¬ p ∣ q ^ b := fun h =>
    hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h))
  have hb' : q ^ b ∣ ordCompl[p] d := Nat.dvd_ordCompl_of_dvd_not_dvd hb hqpd
  have hqp : ¬ q ∣ p ^ P.inertiaDeg ℤ := fun h =>
    hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)).symm
  have hf := inertia_eq_tame_order (d := d) (p := p) P
  rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ hq).mpr (Or.inr hqp),
    Nat.cast_pow, hf]
  simpa only [map_pow, map_one, map_natCast] using
    congrArg (ZMod.castHom hb' (ZMod (q ^ b)))
      (pow_orderOf_eq_one (p : ZMod (ordCompl[p] d)))

/-- Every nonzero integral ideal norm in a cyclotomic field has (q)-free part
congruent to 1 modulo the whole (q)-power dividing the conductor. -/
theorem ideal_angular {q b : ℕ} (hq : q.Prime) (hb : q ^ b ∣ d)
    (I : Ideal (𝓞 K)) (hI : I ≠ 0) :
    ((ordCompl[q] (I.absNorm) : ℕ) : ZMod (q ^ b)) = 1 := by
  suffices H : I = 0 ∨ ((ordCompl[q] (I.absNorm) : ℕ) : ZMod (q ^ b)) = 1 by
    exact H.resolve_left hI
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact Or.inl rfl
  | h₂ I hu =>
    right
    obtain rfl : I = ⊤ := by simpa using hu
    simp
  | h₃ I P hI hP ih =>
    right
    rw [map_mul, Nat.ordCompl_mul, Nat.cast_mul, prime_ideal_angular (d := d) hq hb P hP,
      (ih (right_ne_zero_of_mul hI)).resolve_left (right_ne_zero_of_mul hI), mul_one]

/-- Stronger than the total angular congruence: the full primary component
of each other prime is independently 1, so complete prime supports may be
stripped without changing the congruence. -/
theorem primary_component_angular {q b r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r) (hb : q ^ b ∣ d) (I : Ideal (𝓞 K)) :
    (r : ZMod (q ^ b)) ^ I.absNorm.factorization r = 1 := by
  have hnr : ¬ r ∣ q ^ b := fun h =>
    hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow h)).symm
  have hb' : q ^ b ∣ ordCompl[r] d := Nat.dvd_ordCompl_of_dvd_not_dvd hb hnr
  have he := ideal_norm_factorization_dvd (d := d) hr I
  simpa only [map_pow, map_one, map_natCast] using
    congrArg (ZMod.castHom hb' (ZMod (q ^ b)))
      ((orderOf_dvd_iff_pow_eq_one).mp he)

/-- Principal case: the same statement for the absolute integral field norm. -/
theorem integral_norm_angular {q b : ℕ} (hq : q.Prime) (hb : q ^ b ∣ d)
    (x : 𝓞 K) (hx : x ≠ 0) :
    ((ordCompl[q] ((Algebra.norm ℤ x).natAbs) : ℕ) : ZMod (q ^ b)) = 1 := by
  rw [← Ideal.absNorm_span_singleton]
  exact ideal_angular (d := d) hq hb _ (by simpa using hx)

/-- The exponent statement for a principal integral norm. -/
theorem integral_norm_factorization_dvd {r : ℕ} (hr : r.Prime) (x : 𝓞 K) :
    orderOf (r : ZMod (ordCompl[r] d)) ∣ (Algebra.norm ℤ x).natAbs.factorization r := by
  rw [← Ideal.absNorm_span_singleton]
  exact ideal_norm_factorization_dvd (d := d) hr _

/-- An application-ready deletion lemma for a product of normalized conductor
norms, without requiring the different cyclotomic fields to have the same type. -/
theorem normalized_conductor_projection {ι : Type*} {q b : ℕ}
    (s : Finset ι) (cond R : ι → ℕ)
    (H : ∀ i ∈ s, q ^ b ∣ cond i → ((ordCompl[q] (R i) : ℕ) : ZMod (q ^ b)) = 1) :
    ((ordCompl[q] (∏ i ∈ s, R i) : ℕ) : ZMod (q ^ b)) =
      ((ordCompl[q] (∏ i ∈ s.filter (fun i => ¬ q ^ b ∣ cond i), R i) : ℕ) :
        ZMod (q ^ b)) := by
  classical
  revert H
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a t ha ih =>
    intro H
    have ht := ih (fun i hi => H i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha, Nat.ordCompl_mul, Nat.cast_mul, ht]
    by_cases hd : q ^ b ∣ cond a
    · simp [Finset.filter_insert, hd, H a (Finset.mem_insert_self a t) hd]
    · have hfa : a ∉ t.filter (fun i => ¬ q ^ b ∣ cond i) :=
        fun h => ha (Finset.mem_filter.mp h).1
      rw [Finset.filter_insert]
      simp only [hd, not_false_eq_true, ite_true]
      rw [Finset.prod_insert hfa, Nat.ordCompl_mul, Nat.cast_mul]

/-- A nonsquare residue of a positive integer forces an odd rational prime
exponent whose prime itself is a nonsquare in the same residue ring. -/
theorem exists_odd_prime_of_nonsquare_residue {N m : ℕ} (hN : N ≠ 0)
    (h : ¬ IsSquare (N : ZMod m)) :
    ∃ r ∈ N.primeFactors, Odd (N.factorization r) ∧ ¬ IsSquare (r : ZMod m) := by
  classical
  by_contra H
  push Not at H
  have hs : ∀ r ∈ N.primeFactors, IsSquare ((r : ZMod m) ^ N.factorization r) := by
    intro r hr
    by_cases he : Even (N.factorization r)
    · exact he.isSquare_pow _
    · exact (H r hr (Nat.not_even_iff_odd.mp he)).pow _
  apply h
  have heq : (∏ r ∈ N.primeFactors, (r : ZMod m) ^ N.factorization r) = (N : ZMod m) := by
    simpa only [Nat.cast_prod, Nat.cast_pow] using
      congrArg (fun a : ℕ => (a : ZMod m)) (Nat.prod_primeFactors_pow_factorization hN).symm
  rw [← heq]
  exact Finset.isSquare_prod _ hs

/-- Project the (q)-free part first, then extract a prime from any surviving
nonsquare residue. The reported exponent is in the entire product, not only
in the retained conductor layers. -/
theorem projected_nonsquare_forces_odd_prime {ι : Type*} {q b : ℕ} (hq : q.Prime)
    (s : Finset ι) (cond R : ι → ℕ)
    (H : ∀ i ∈ s, q ^ b ∣ cond i → ((ordCompl[q] (R i) : ℕ) : ZMod (q ^ b)) = 1)
    (hN : (∏ i ∈ s, R i) ≠ 0)
    (h : ¬ IsSquare ((ordCompl[q] (∏ i ∈ s.filter (fun i => ¬ q ^ b ∣ cond i), R i) : ℕ)
      : ZMod (q ^ b))) :
    ∃ r : ℕ, r.Prime ∧ r ≠ q ∧ Odd ((∏ i ∈ s, R i).factorization r) ∧
      ¬ IsSquare (r : ZMod (q ^ b)) := by
  rw [← normalized_conductor_projection s cond R H] at h
  obtain ⟨r, hr, ho, hs⟩ :=
    exists_odd_prime_of_nonsquare_residue (Nat.ordCompl_pos q hN).ne' h
  have hp : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hne : r ≠ q := by
    rintro rfl
    exact Nat.not_dvd_ordCompl hq hN (Nat.dvd_of_mem_primeFactors hr)
  rw [Nat.factorization_ordCompl, Finsupp.erase_ne hne] at ho
  exact ⟨r, hp, hne, ho, hs⟩

end Yamamura.Research.CyclotomicAngularNorm

