module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.Ring

/-! # Keeping the odd part of local orders while changing the conductor

The set A below depends only on the f-values (in the application these are
the odd parts of the orders modulo primes). It works for all conductors at once.
-/

public section
namespace Yamamura.Research.OddOrderSelection

open Finset

/-- One index per prime of the lcm suffices to test all the divisibilities. -/
theorem select (S : Finset ℕ) (f : ℕ → ℕ) (h : ∀ r ∈ S, f r ≠ 0) :
    ∃ A ⊆ S, A.card ≤ (S.lcm f).primeFactors.card ∧
      ∀ M : ℕ, M ≠ 0 → (∀ r ∈ A, f r ∣ M) → ∀ r ∈ S, f r ∣ M := by
  classical
  by_cases hs : S.Nonempty
  · let g := S.lcm f
    have hg : g ≠ 0 := fun he => by
      obtain ⟨r,hr,hr0⟩ := lcm_eq_zero_iff.mp he
      exact h r hr hr0
    choose a ha hb using fun p : ℕ =>
      S.exists_max_image (fun r => (f r).factorization p) hs
    refine ⟨g.primeFactors.image a, ?_, card_image_le, ?_⟩
    · intro i hi
      obtain ⟨p,_,rfl⟩ := mem_image.mp hi
      exact ha p
    intro M hM hd r hr
    apply (Nat.factorization_prime_le_iff_dvd (h r hr) hM).mp
    intro p hp
    by_cases hpr : p ∣ f r
    · have hpg : p ∈ g.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, hpr.trans (dvd_lcm hr), hg⟩
      exact (hb p r hr).trans
        ((Nat.factorization_prime_le_iff_dvd (h _ (ha p)) hM).mpr
          (hd _ (mem_image_of_mem a hpg)) p hp)
    rw [Nat.factorization_eq_zero_of_not_dvd hpr]
    exact Nat.zero_le _
  · simp only [not_nonempty_iff_eq_empty.mp hs]
    exact ⟨∅, by simp⟩

private theorem ord {p d k : ℕ} :
    orderOf (p : ZMod d) ∣ k ↔ p ^ k ≡ 1 [MOD d] := by
  rw [orderOf_dvd_iff_pow_eq_one, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod d),
    ZMod.natCast_eq_natCast_iff]

private theorem combine (T : Finset ℕ) {d n a : ℕ}
    (hs : T ⊆ n.primeFactors) (hm : ∀ r ∈ T, ¬ r ∣ d)
    (hd : a ≡ 1 [MOD d]) (ht : ∀ r ∈ T, a ≡ 1 [MOD r]) :
    a ≡ 1 [MOD d * ∏ r ∈ T, r] := by
  induction T using Finset.induction_on with
  | empty => simpa
  | @insert r T hr ih =>
    have hp := Nat.prime_of_mem_primeFactors (hs (mem_insert_self r T))
    have hc : r.Coprime (d * ∏ s ∈ T, s) := by
      apply Nat.Coprime.mul_right (hp.coprime_iff_not_dvd.mpr (hm r (mem_insert_self _ _)))
      apply Nat.coprime_prod_right_iff.mpr
      intro s h
      exact (Nat.coprime_primes hp (Nat.prime_of_mem_primeFactors
        (hs (mem_insert_of_mem h)))).mpr (by rintro rfl; contradiction)
    rw [prod_insert hr, mul_left_comm, ← Nat.modEq_and_modEq_iff_modEq_mul hc]
    exact ⟨ht r (mem_insert_self _ _), ih (fun _ h => hs (mem_insert_of_mem h))
      (fun _ h => hm _ (mem_insert_of_mem h)) (fun _ h => ht _ (mem_insert_of_mem h))⟩

-- The residue and quotient injection is from #1000, UpperConductorSupport.lift_order.
private lemma lift_order {p d Q : ℕ} (hQ : 0 < Q) (hd : d ∣ Q)
    (hc : p.Coprime Q) (hc' : p.Coprime d) :
    orderOf (p : ZMod Q) ≤ orderOf (ZMod.unitOfCoprime p hc') * (Q / d) := by
  have hdpos := Nat.pos_of_dvd_of_pos hd hQ
  let : NeZero d := ⟨hdpos.ne'⟩
  let u := ZMod.unitOfCoprime p hc
  let v := ZMod.unitOfCoprime p hc'
  have h : (range (orderOf u)).card ≤ (range (orderOf v) ×ˢ range (Q / d)).card := by
    apply card_le_card_of_injOn (fun i => (i % orderOf v, (p ^ i % Q) / d))
    · intro i _
      refine mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (orderOf_pos v)), mem_range.mpr ?_⟩
      rw [Nat.div_lt_iff_lt_mul hdpos, Nat.div_mul_cancel hd]
      exact Nat.mod_lt _ hQ
    · intro i hi j hj hij
      obtain ⟨he,ht⟩ := Prod.mk.inj hij
      have hm := congrArg Units.val (pow_inj_mod.mpr he : v ^ i = v ^ j)
      simp only [Units.val_pow_eq_pow_val, v, ZMod.coe_unitOfCoprime,
        ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff'] at hm
      have heq := Nat.ext_div_modEq ht (by
        change p ^ i % Q % d = p ^ j % Q % d
        rw [Nat.mod_mod_of_dvd _ hd, Nat.mod_mod_of_dvd _ hd, hm])
      have hu : u ^ i = u ^ j := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
        simp only [u, ZMod.coe_unitOfCoprime, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff', heq]
      have hh := pow_inj_mod.mp hu
      rwa [Nat.mod_eq_of_lt (mem_range.mp hi), Nat.mod_eq_of_lt (mem_range.mp hj)] at hh
  rw [card_range, card_product, card_range, card_range, ← orderOf_units (y := u),
    show u.val = (p : ZMod Q) from ZMod.coe_unitOfCoprime _ _] at h
  exact h

/-- The set A is chosen before d and U. Taking f to be the odd part of
the order, U can contain any missing primes outside A at which the
2-part of the order is at most two. The factor 2 is paid only once. -/
theorem uniform_bound {n p : ℕ} (hn : 0 < n) (hc : p.Coprime n) (f : ℕ → ℕ)
    (hf : ∀ r ∈ n.primeFactors, f r ∣ orderOf (p : ZMod r)) :
    ∃ A ⊆ n.primeFactors, A.card ≤ (n.primeFactors.lcm f).primeFactors.card ∧
      ∀ d : ℕ, d ∣ n → ∀ U : Finset ℕ, U ⊆ n.primeFactors →
        (∀ r ∈ U, ¬r ∣ d ∧ r ∉ A ∧ orderOf (p : ZMod r) ∣ 2 * f r) →
        orderOf (p : ZMod n) * (∏ r ∈ U, r) ≤ 2 * orderOf (p : ZMod d) * (n / d) := by
  have he (r : ℕ) (hr : r ∈ n.primeFactors) : orderOf (p : ZMod r) ∣ r-1 :=
    ord.mpr (Nat.ModEq.pow_card_sub_one_eq_one (Nat.prime_of_mem_primeFactors hr)
      (hc.of_dvd_right (Nat.dvd_of_mem_primeFactors hr)))
  have hpos (r : ℕ) (hr : r ∈ n.primeFactors) : 0 < r-1 :=
    Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hr).one_lt
  obtain ⟨A, hA, ha, htest⟩ := select n.primeFactors f fun r hr =>
    (Nat.pos_of_dvd_of_pos ((hf r hr).trans (he r hr)) (hpos r hr)).ne'
  refine ⟨A, hA, ha, ?_⟩
  intro d hd U hu hU
  let T := n.primeFactors.filter fun r => ¬r ∣ d
  have hT : T ⊆ n.primeFactors := filter_subset _ _
  have hm (r : ℕ) (hr : r ∈ T) := (mem_filter.mp hr).2
  have hut : U ⊆ T := fun r hr => mem_filter.mpr ⟨hu hr, (hU r hr).1⟩
  let V := T \ U
  let D := d * ∏ r ∈ T, r
  have hD : D ∣ n := by
    have hcop : d.Coprime (∏ r ∈ T, r) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro r hr
      exact ((Nat.prime_of_mem_primeFactors (hT hr)).coprime_iff_not_dvd.mpr (hm r hr)).symm
    exact hcop.mul_dvd_of_dvd_of_dvd hd
      ((prod_dvd_prod_of_subset _ _ id hT).trans (Nat.prod_primeFactors_dvd n))
  let b := orderOf (p : ZMod d)
  let M := b * ∏ r ∈ V, (r-1)
  have hd0 := Nat.pos_of_dvd_of_pos hd hn
  have hb : 0 < b := Nat.pos_of_dvd_of_pos
    (ord.mpr (Nat.ModEq.pow_totient (hc.of_dvd_right hd))) (Nat.totient_pos.mpr hd0)
  have hM : 0 < M := Nat.mul_pos hb
    (prod_pos (fun r hr => hpos r (hT (mem_sdiff.mp hr).1)))
  have hV (r : ℕ) (hr : r ∈ V) : orderOf (p : ZMod r) ∣ M :=
    (he r (hT (mem_sdiff.mp hr).1)).trans
      ((dvd_prod_of_mem (fun s : ℕ => s-1) hr).trans (dvd_mul_left _ _))
  have htest' := htest M hM.ne' (by
    intro r hr
    apply (hf r (hA hr)).trans
    by_cases hrd : r ∣ d
    · have ho : p ^ b ≡ 1 [MOD d] := ord.mp (dvd_refl _)
      exact (ord.mpr (ho.of_dvd hrd)).trans (dvd_mul_right _ _)
    · exact hV r (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hA hr, hrd⟩, fun h => (hU r h).2.1 hr⟩))
  have hl : orderOf (p : ZMod D) ∣ 2 * M := by
    apply ord.mpr
    apply combine T hT hm (ord.mp ((dvd_mul_right b _).trans (dvd_mul_left M 2)))
    intro r hr
    apply ord.mp
    by_cases hh : r ∈ U
    · exact (hU r hh).2.2.trans (Nat.mul_dvd_mul_left _ (htest' r (hu hh)))
    exact (hV r (mem_sdiff.mpr ⟨hr,hh⟩)).trans (dvd_mul_left _ _)
  have hlift := lift_order hn hD hc (hc.of_dvd_right hD)
  rw [← orderOf_units, ZMod.coe_unitOfCoprime] at hlift
  have hle : M ≤ b * ∏ r ∈ V, r :=
    Nat.mul_le_mul_left b (prod_le_prod (fun i _ => Nat.sub_le i 1))
  have hdiv : (∏ r ∈ V, r) * (∏ r ∈ U, r) * (n / D) = n / d := by
    rw [show (∏ r ∈ V, r) * (∏ r ∈ U, r) = ∏ r ∈ T, r from prod_sdiff hut]
    apply Nat.eq_of_mul_eq_mul_left hd0
    rw [← mul_assoc, Nat.mul_div_cancel' hd]
    exact Nat.mul_div_cancel' hD
  calc
    _ ≤ (2 * (b * ∏ r ∈ V, r)) * (n / D) * (∏ r ∈ U, r) :=
      Nat.mul_le_mul_right _ (hlift.trans (Nat.mul_le_mul_right _
        ((Nat.le_of_dvd (Nat.mul_pos (by decide) hM) hl).trans (Nat.mul_le_mul_left _ hle))))
    _ = 2 * b * ((∏ r ∈ V, r) * (∏ r ∈ U, r) * (n / D)) := by ring
    _ = _ := by rw [hdiv]

end Yamamura.Research.OddOrderSelection
