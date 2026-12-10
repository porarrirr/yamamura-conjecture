import Yamamura.Research.ActualAngularSelector

set_option autoImplicit false

namespace Yamamura.Research.ActualAngularBlockCut

open ActualAngularSelector ClearedTruncatedLog TruncatedLogConductorProduct

/-- The actual nonidentity conductor indices. -/
abbrev indices (n : ℕ) : Finset ℕ := n.divisors.erase 1

/-- Absolute norm product for a chosen conductor block. -/
noncomputable def block (n : ℕ) (S : Finset ℕ) : ℕ :=
  ∏ d ∈ S, factorAbs n d

private theorem index_gt_one {n d : ℕ} (h : d ∈ indices n) : 1 < d := by
  have hp := Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase h)
  have he := Finset.ne_of_mem_erase h
  omega

theorem block_ne_zero {n : ℕ} (hn : 2 ≤ n) {S : Finset ℕ} (hS : S ⊆ indices n) :
    block n S ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro d hd
  exact Int.natAbs_ne_zero.mpr (nonzero_actual_resultant n d hn (index_gt_one (hS hd)))

theorem block_factorization {n p : ℕ} (hn : 2 ≤ n) {S : Finset ℕ} (hS : S ⊆ indices n) :
    (block n S).factorization p = ∑ d ∈ S, (factorAbs n d).factorization p := by
  have hnz (d : ℕ) (hd : d ∈ S) : factorAbs n d ≠ 0 :=
    Int.natAbs_ne_zero.mpr (nonzero_actual_resultant n d hn (index_gt_one (hS hd)))
  unfold block
  rw [Nat.factorization_prod hnz, Finsupp.finsetSum_apply]

private theorem block_full (n : ℕ) : (conductorProduct n).natAbs = block n (indices n) := by
  unfold conductorProduct block
  exact map_prod Int.natAbsHom _ _

/-- The checked contract for a numerical or general block certificate.
The collision constraint is needed only for q-nonresidue primes larger than B,
and only if the block's exponent at that prime is odd. -/
structure Certificate (n q B : ℕ) (S : Finset ℕ) where
  subset : S ⊆ indices n
  retained : ℕ
  stripped : ℕ
  eq_mul : block n S = stripped * retained
  small : ∀ p : ℕ, p.Prime → p ∣ stripped → p ≤ B
  above : ∀ p : ℕ, p.Prime → ¬ IsSquare (p : ZMod q) →
    Odd (retained.factorization p) → B < p
  negative : ¬ IsSquare (retained : ZMod q)
  no_collision : ∀ p : ℕ, p.Prime → B < p → ¬ IsSquare (p : ZMod q) →
    Odd ((block n S).factorization p) → ∀ d ∈ indices n \ S, ¬ q ∣ d →
    Even ((factorAbs n d).factorization p)

/-- A sufficient collision cap can be computed without factoring any of the
norms. Only q-nonresidue prime divisors above B of this gcd need exclusion. -/
def Certificate.ofGcdExclusion {n q B : ℕ} {S : Finset ℕ} {U V : ℕ}
    (hS : S ⊆ indices n)
    (heq : block n S = V * U)
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ V → p ≤ B)
    (habove : ∀ p : ℕ, p.Prime → ¬ IsSquare (p : ZMod q) → Odd (U.factorization p) → B < p)
    (hneg : ¬ IsSquare (U : ZMod q))
    (hgcd : ∀ p : ℕ, p.Prime → B < p → ¬ IsSquare (p : ZMod q) →
      ¬ p ∣ U.gcd (block n ((indices n \ S).filter fun d => ¬ q ∣ d))) :
    Certificate n q B S where
  subset := hS
  retained := U
  stripped := V
  eq_mul := heq
  small := hsmall
  above := habove
  negative := hneg
  no_collision := by
    intro p hp hB hn hOdd d hd hqd
    have hpu : p ∣ U := by
      have hmul : p ∣ V * U := by
        by_contra hh
        simp [heq, Nat.factorization_eq_zero_of_not_dvd hh] at hOdd
      exact (hp.dvd_mul.mp hmul).resolve_left fun hv => (Nat.not_le_of_gt hB) (hsmall p hp hv)
    have hh : ¬ p ∣ factorAbs n d := by
      intro hpd
      apply hgcd p hp hB hn
      apply Nat.dvd_gcd hpu
      exact hpd.trans (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hd, hqd⟩))
    rw [Nat.factorization_eq_zero_of_not_dvd hh]
    decide

structure BlockWitness (n q B : ℕ) (S : Finset ℕ) (p : ℕ) : Prop where
  prime : p.Prime
  above : B < p
  negative : ¬ IsSquare (p : ZMod q)
  odd_block : Odd ((block n S).factorization p)
  even_outside : ∀ d ∈ indices n \ S, Even ((factorAbs n d).factorization p)
  odd_product : Odd ((conductorProduct n).natAbs.factorization p)

/-- A single cut yields a witness even when the omitted actual factors
make the total angular residue a square. -/
theorem exists_of_certificate {n q B : ℕ} (hn : 2 ≤ n) (hq : q.Prime)
    {S : Finset ℕ} (c : Certificate n q B S) : ∃ p, BlockWitness n q B S p := by
  have hnz := block_ne_zero hn c.subset
  rw [c.eq_mul] at hnz
  have hs := left_ne_zero_of_mul hnz
  have hu := right_ne_zero_of_mul hnz
  obtain ⟨p, hp, ho, hneg⟩ :=
    CyclotomicAngularNorm.exists_odd_prime_of_nonsquare_residue hu c.negative
  have hP := Nat.prime_of_mem_primeFactors hp
  have hpB := c.above p hP hneg ho
  have hsd : ¬ p ∣ c.stripped := fun h => (Nat.not_le_of_gt hpB) (c.small p hP h)
  have hblock : Odd ((block n S).factorization p) := by
    rw [c.eq_mul, Nat.factorization_mul hs hu, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hsd, zero_add]
    exact ho
  have hnot : p ≠ q := by
    rintro rfl
    apply hneg
    simp
  have hExt : ∀ d ∈ indices n \ S, Even ((factorAbs n d).factorization p) := by
    intro d hd
    by_cases hqd : q ∣ d
    · by_contra he
      have hd' := index_gt_one (Finset.mem_sdiff.mp hd).1
      exact hneg (isSquare_at_tame_divisor_of_odd_factor_exponent hd' hP hqd
        (fun hh => hnot ((Nat.prime_dvd_prime_iff_eq hP hq).mp hh))
        (Nat.not_even_iff_odd.mp he))
    · exact c.no_collision p hP hpB hneg hblock d hd hqd
  have hAll : Odd ((conductorProduct n).natAbs.factorization p) := by
    rw [block_full, block_factorization hn (fun _ h => h), ← Finset.sum_sdiff c.subset]
    exact (Finset.even_sum _ hExt).add_odd ((block_factorization hn c.subset) ▸ hblock)
  exact ⟨p, hP, hpB, hneg, hblock, hExt, hAll⟩

/-- An arbitrary finite family of pairwise disjoint certified blocks at
the same detector yields that many distinct rational odd-valuation primes. -/
theorem injective_of_certificates {ι : Type*} {n q B : ℕ} (hn : 2 ≤ n) (hq : q.Prime)
    (I : Finset ι) (S : I → Finset ℕ)
    (hDisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (c : ∀ i, Certificate n q B (S i)) :
    ∃ f : I ↪ ℕ, ∀ i, BlockWitness n q B (S i) (f i) := by
  classical
  choose f hf using fun i => exists_of_certificate hn hq (c i)
  refine ⟨⟨f, ?_⟩, hf⟩
  intro i j h
  by_contra hij
  have hE : Even ((block n (S j)).factorization (f i)) := by
    rw [block_factorization hn (c j).subset]
    exact Finset.even_sum _ fun d hd =>
      (hf i).even_outside d (Finset.mem_sdiff.mpr
        ⟨(c j).subset hd, fun hi => (Finset.disjoint_left.mp (hDisj i j hij)) hi hd⟩)
  exact (Nat.not_even_iff_odd.mpr (hf j).odd_block) (h ▸ hE)

/-- A batch gcd certificate excludes a range without requiring unrelated
residue classes to be stripped from the retained norm. -/
theorem above_of_batch_coprime {U M q B : ℕ} (hM : U.Coprime M)
    (hCover : ∀ p : ℕ, p.Prime → p ≤ B → ¬ IsSquare (p : ZMod q) →
      Odd (U.factorization p) → p ∣ M) :
    ∀ p : ℕ, p.Prime → ¬ IsSquare (p : ZMod q) → Odd (U.factorization p) → B < p := by
  intro p hp hn hOdd
  by_contra hb
  have hU : p ∣ U := by
    by_contra h'
    simp [Nat.factorization_eq_zero_of_not_dvd h'] at hOdd
  exact hp.not_dvd_one (hM.gcd_eq_one ▸ Nat.dvd_gcd hU
    (hCover p hp (Nat.le_of_not_gt hb) hn hOdd))

/-- For the two-column case of #540 no high conductor needs to be evaluated. -/
theorem q_free_indices_at_nine_mul_square {n q d : ℕ} (hq : q.Prime)
    (hn : n = 9 * q^2) (hd : d ∈ indices n) (hqd : ¬ q ∣ d) :
    d = 3 ∨ d = 9 := by
  have hdiv := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd)
  rw [hn] at hdiv
  have hcop := ((hq.coprime_iff_not_dvd.mpr hqd).pow_left 2).symm
  have h9 : d ∣ 9 := hcop.dvd_of_dvd_mul_right hdiv
  have H : ∀ j ∈ Nat.divisors 9, j = 1 ∨ j = 3 ∨ j = 9 := by decide
  exact (H d (Nat.mem_divisors.mpr ⟨h9, by decide⟩)).resolve_left (Finset.ne_of_mem_erase hd)

/-- The strict prime-census filter for both retained small conductors.
It allows all three odd-order residue classes modulo 9, not just split roots. -/
theorem mod_three_eq_one_of_odd_three_or_nine {n d p : ℕ}
    (hd : d = 3 ∨ d = 9) (hp : p.Prime) (hp3 : p ≠ 3)
    (hOdd : Odd ((factorAbs n d).factorization p)) :
    p % 3 = 1 := by
  have hd' : 1 < d := by omega
  have h3d : 3 ∣ d := by rcases hd with rfl | rfl <;> decide
  have h3 : Nat.Prime 3 := by decide
  obtain ⟨a, ha⟩ := isSquare_at_tame_divisor_of_odd_factor_exponent hd' hp h3d
      (fun h => hp3 ((Nat.prime_dvd_prime_iff_eq hp h3).mp h)) hOdd
  have H : ∀ a : ZMod 3, a*a = 0 ∨ a*a = 1 := by decide
  have hNz : (p : ZMod 3) ≠ 0 := by
    intro h
    exact hp3 ((Nat.prime_dvd_prime_iff_eq h3 hp).mp
      ((ZMod.natCast_eq_zero_iff p 3).mp h)).symm
  have hOne : (p : ZMod 3) = 1 := ha.trans ((H a).resolve_left (fun hh => hNz (ha.trans hh)))
  simpa [show (1 : ZMod 3).val = 1 by decide] using congrArg ZMod.val hOne

/-- A concrete two-column certificate for the whole n=9q² family,
allowing the low side of each column to be stripped independently. -/
theorem two_of_nine_mul_square {n q B U V A C : ℕ}
    (hn : n = 9*q^2) (hq : q.Prime)
    (h3 : factorAbs n 3 = A*U) (h9 : factorAbs n 9 = C*V)
    (hsmall3 : ∀ p : ℕ, p.Prime → p ∣ A → p ≤ B)
    (hsmall9 : ∀ p : ℕ, p.Prime → p ∣ C → p ≤ B)
    (habove3 : ∀ p : ℕ, p.Prime → ¬ IsSquare (p : ZMod q) →
      Odd (U.factorization p) → B < p)
    (habove9 : ∀ p : ℕ, p.Prime → ¬ IsSquare (p : ZMod q) →
      Odd (V.factorization p) → B < p)
    (hneg3 : ¬ IsSquare (U : ZMod q)) (hneg9 : ¬ IsSquare (V : ZMod q))
    (hUV : U.Coprime V) :
    ∃ p r, p ≠ r ∧ BlockWitness n q B {3} p ∧ BlockWitness n q B {9} r := by
  have hn' : 2 ≤ n := by
    have hmul := Nat.mul_le_mul_left 9 (Nat.one_le_pow 2 q hq.pos)
    omega
  have h3m : 3 ∈ indices n := by
    apply Finset.mem_erase.mpr
    refine ⟨by decide, Nat.mem_divisors.mpr ⟨?_, by omega⟩⟩
    rw [hn]
    exact dvd_mul_of_dvd_left (by decide) _
  have h9m : 9 ∈ indices n := by
    apply Finset.mem_erase.mpr
    refine ⟨by decide, Nat.mem_divisors.mpr ⟨?_, by omega⟩⟩
    rw [hn]
    exact dvd_mul_right _ _
  let cb3 : Certificate n q B {3} :=
    { subset := fun _ hd => Finset.mem_singleton.mp hd ▸ h3m
      retained := U
      stripped := A
      eq_mul := by simpa [block] using h3
      small := hsmall3
      above := habove3
      negative := hneg3
      no_collision := by
        intro p hp hB _ hO d hd hqd
        have hd9 := (q_free_indices_at_nine_mul_square hq hn (Finset.mem_sdiff.mp hd).1 hqd)
          |>.resolve_left (fun hh => (Finset.mem_sdiff.mp hd).2 (Finset.mem_singleton.mpr hh))
        have hU : p ∣ U := by
          have hprod : p ∣ A*U := by
            by_contra hh
            simp [block, h3, Nat.factorization_eq_zero_of_not_dvd hh] at hO
          exact (hp.dvd_mul.mp hprod).resolve_left
            (fun hh => (Nat.not_le_of_gt hB) (hsmall3 p hp hh))
        have hV : ¬ p ∣ V := fun hpv => hp.not_dvd_one (hUV.gcd_eq_one ▸ Nat.dvd_gcd hU hpv)
        have hC : ¬ p ∣ C := fun hh => (Nat.not_le_of_gt hB) (hsmall9 p hp hh)
        have hnV : ¬ p ∣ C*V := fun hh => (hp.dvd_mul.mp hh).elim hC hV
        rw [hd9, h9, Nat.factorization_eq_zero_of_not_dvd hnV]
        decide }
  let cb9 : Certificate n q B {9} :=
    { subset := fun _ hd => Finset.mem_singleton.mp hd ▸ h9m
      retained := V
      stripped := C
      eq_mul := by simpa [block] using h9
      small := hsmall9
      above := habove9
      negative := hneg9
      no_collision := by
        intro p hp hB _ hO d hd hqd
        have hd3 := (q_free_indices_at_nine_mul_square hq hn (Finset.mem_sdiff.mp hd).1 hqd)
          |>.resolve_right (fun hh => (Finset.mem_sdiff.mp hd).2 (Finset.mem_singleton.mpr hh))
        have hV : p ∣ V := by
          have hprod : p ∣ C*V := by
            by_contra hh
            simp [block, h9, Nat.factorization_eq_zero_of_not_dvd hh] at hO
          exact (hp.dvd_mul.mp hprod).resolve_left
            (fun hh => (Nat.not_le_of_gt hB) (hsmall9 p hp hh))
        have hU : ¬ p ∣ U := fun hpu => hp.not_dvd_one (hUV.gcd_eq_one ▸ Nat.dvd_gcd hpu hV)
        have hA : ¬ p ∣ A := fun hh => (Nat.not_le_of_gt hB) (hsmall3 p hp hh)
        have hnU : ¬ p ∣ A*U := fun hh => (hp.dvd_mul.mp hh).elim hA hU
        rw [hd3, h3, Nat.factorization_eq_zero_of_not_dvd hnU]
        decide }
  obtain ⟨p, hp⟩ := exists_of_certificate hn' hq cb3
  obtain ⟨r, hr⟩ := exists_of_certificate hn' hq cb9
  refine ⟨p, r, ?_, hp, hr⟩
  rintro rfl
  have hO : Odd ((factorAbs n 9).factorization p) := by simpa [block] using hr.odd_block
  exact (Nat.not_even_iff_odd.mpr hO)
    (hp.even_outside 9 (Finset.mem_sdiff.mpr ⟨h9m, by decide⟩))

/-- Direct actual discriminant implication at every odd square degree. -/
theorem discr_not_square_of_certificate {n s q B : ℕ} (hn : 2 ≤ n)
    (hns : n = s*s) (hs : Odd s) (hq : q.Prime)
    {S : Finset ℕ} (c : Certificate n q B S) :
    ¬ IsSquare (Yamamura.truncatedLog n).discr := by
  obtain ⟨p, hp⟩ := exists_of_certificate hn hq c
  exact discr_not_isSquare_of_odd_conductorProduct hns hs hp.odd_product

end Yamamura.Research.ActualAngularBlockCut
