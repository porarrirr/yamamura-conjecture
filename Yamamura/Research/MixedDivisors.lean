module

public import Yamamura.Research.TruncatedLogConductorProduct
public import Yamamura.Research.SecondBandCoefficients
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-! # Mixed odd conductors at a single degree

The characteristic-prime theorem for Mersenne numbers and the distribution
of testing primes are explicit inputs. The two kinds of primes play different
roles. All resultants use the same truncation, even at proper divisors.
-/

@[expose] public section
namespace Yamamura.Research.MixedDivisors

open Polynomial ClearedTruncatedLog

/-- Granville, Theorem 1, specialized to the Mersenne sequence above index six. -/
def MersenneInput : Prop :=
  ∀ j : ℕ, 6 < j → ∃ r : ℕ, r.Prime ∧ Odd ((2^j - 1 : ℕ).factorization r) ∧
    ∀ i : ℕ, 0 < i → i < j → ¬r ∣ 2^i - 1

noncomputable def atom (d : ℕ) : ℕ := (eval (-2 : ℤ) (cyclotomic d ℤ)).natAbs

noncomputable def actual (n d : ℕ) : ℤ :=
  (cyclotomic d ℤ).resultant (integralPoly n (denominator n))

variable {d n p B : ℕ}

private theorem all_atoms (ho : Odd d) :
    ∏ i ∈ d.divisors, atom i = 2^d + 1 := by
  unfold atom
  rw [← Int.natAbs_prod, ← eval_prod, prod_cyclotomic_eq_X_pow_sub_one ho.pos,
    eval_sub, eval_pow, eval_X, eval_one, ho.neg_pow, show -(2:ℤ)^d - 1 = -(2^d+1) by ring,
    Int.natAbs_neg, show (2:ℤ)^d + 1 = ↑((2:ℕ)^d + 1) by simp, Int.natAbs_natCast]

private theorem split_mersenne (d : ℕ) :
    2^(2*d) - 1 = (2^d - 1) * (2^d + 1) := by
  have h : 1 ≤ 2^d := Nat.one_le_pow d 2 (by decide)
  rw [two_mul, pow_add, Nat.sub_mul, one_mul, mul_add, mul_one]
  omega

private theorem atom_dvd (ho : Odd d) : atom d ∣ 2^d + 1 := by
  rw [← all_atoms ho]
  exact Finset.dvd_prod_of_mem atom (Nat.mem_divisors.mpr ⟨dvd_refl _, ho.pos.ne'⟩)

private theorem atom_ne (ho : Odd d) : atom d ≠ 0 :=
  ne_zero_of_dvd_ne_zero (Nat.succ_ne_zero (2^d)) (atom_dvd ho)

/-- At a characteristic prime of the Mersenne number of index 2d,
all the odd valuation is in the single atom d. -/
theorem last_atom (hg : MersenneInput) (hd : 3 < d) (ho : Odd d) :
    ∃ r : ℕ, r.Prime ∧ Odd ((atom d).factorization r) ∧
      ∀ i : ℕ, Odd i → i < d → ¬r ∣ atom i := by
  obtain ⟨r, hr, hv, hmin⟩ := hg (2*d) (by omega)
  have avoid (i : ℕ) (hi : Odd i) (hlt : i < d) : ¬r ∣ atom i := by
    intro h
    apply hmin (2*i) (by have := hi.pos; omega) (by omega)
    rw [split_mersenne]
    exact dvd_mul_of_dvd_right (h.trans (atom_dvd hi)) _
  refine ⟨r, hr, ?_, avoid⟩
  have hpow : 1 < 2^d := one_lt_pow₀ (by decide) ho.pos.ne'
  rw [split_mersenne, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (hmin d ho.pos (by omega)), zero_add,
    ← all_atoms ho, Nat.factorization_prod_apply (g := atom)
      (fun i hi => atom_ne (ho.of_dvd_nat (Nat.mem_divisors.mp hi).1))] at hv
  rw [Finset.sum_eq_single_of_mem d (Nat.mem_divisors.mpr ⟨dvd_refl _, ho.pos.ne'⟩)] at hv
  · exact hv
  intro i hi hne
  have hdiv := (Nat.mem_divisors.mp hi).1
  exact Nat.factorization_eq_zero_of_not_dvd
    (avoid i (ho.of_dvd_nat hdiv) (lt_of_le_of_ne (Nat.le_of_dvd ho.pos hdiv) hne))

/-- No squarefreeness, balance, or restriction on repetitions in the index. -/
theorem independent (hg : MersenneInput) {s : Finset ℕ} (hne : s.Nonempty)
    (hs : ∀ i ∈ s, 2 < i ∧ Odd i) : ¬IsSquare (∏ i ∈ s, atom i) := by
  let k := s.max' hne
  have hk : k ∈ s := s.max'_mem hne
  have hmax (i) (hi : i ∈ s) : i ≤ k := s.le_max' i hi
  by_cases h : 3 < k
  · obtain ⟨r, hr, hv, ha⟩ := last_atom hg h (hs k hk).2
    intro hsq
    have he := Nat.isSquare_iff_even_factorization.mp hsq r hr
    rw [Nat.factorization_prod_apply (g := atom) (fun i hi => atom_ne (hs i hi).2),
      Finset.sum_eq_single_of_mem k hk (fun i hi hne' =>
        Nat.factorization_eq_zero_of_not_dvd
          (ha i (hs i hi).2 (lt_of_le_of_ne (hmax i hi) hne')))] at he
    exact Nat.not_even_iff_odd.mpr hv he
  have hall (i) (hi : i ∈ s) : i = 3 := by
    have := (hs i hi).1
    have := hmax i hi
    omega
  have he : s = {3} := by
    ext i
    rw [Finset.mem_singleton]
    exact ⟨hall i, fun hi => (hi.symm ▸ (hall k hk ▸ hk : 3 ∈ s))⟩
  have h3 : atom 3 = 3 := by
    norm_num [atom, cyclotomic_three]
  rw [he, Finset.prod_singleton, h3]
  exact Nat.prime_three.prime.not_isSquare

private theorem cast_atom (hd : 2 < d) (R : Type*) [CommRing R] :
    (atom d : R) = eval (-2 : R) (cyclotomic d R) := by
  have h : (atom d : ℤ) = eval (-2 : ℤ) (cyclotomic d ℤ) :=
    Int.natAbs_of_nonneg (cyclotomic_pos hd (-2 : ℤ)).le
  rw [← Int.cast_natCast, h]
  simpa using (eval_intCast_map (Int.castRingHom R) (cyclotomic d ℤ) (-2)).symm

/-- The logarithmic size cost of an atom is at most φ(d) log 3. -/
theorem atom_bound (hd : 2 < d) : atom d ≤ 3^d.totient := by
  have hd0 : d ≠ 0 := by omega
  have hz := Complex.isPrimitiveRoot_exp d hd0
  have hnorm : ‖(atom d : ℂ)‖ ≤ (3 : ℝ)^d.totient := by
    rw [cast_atom hd, cyclotomic_eq_prod_X_sub_primitiveRoots hz, eval_prod,
      norm_prod]
    calc
      _ ≤ ∏ _z ∈ primitiveRoots d ℂ, (3 : ℝ) := by
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro z hz'
        rw [eval_sub, eval_X, eval_C]
        apply (norm_sub_le _ _).trans
        rw [((mem_primitiveRoots (by omega : 0 < d)).mp hz').norm'_eq_one hd0]
        norm_num
      _ = _ := by rw [Finset.prod_const, Complex.card_primitiveRoots]
  rw [Complex.norm_natCast] at hnorm
  exact_mod_cast hnorm

section Residues

variable [hp : Fact p.Prime] {e : ℕ}

/-- The second polynomial can lose degree upon reduction. Monicity of
the first makes every padding factor one, as in PR #926. -/
private theorem cast_resultant (f g : ℤ[X]) (hf : f.Monic) :
    ((f.resultant g : ℤ) : ZMod p) =
      (f.map (Int.castRingHom (ZMod p))).resultant (g.map (Int.castRingHom (ZMod p))) := by
  let t := Int.castRingHom (ZMod p)
  change t (f.resultant g) = _
  rw [← resultant_map_map, hf.natDegree_map]
  have h := resultant_add_right_deg (f.map t) (g.map t) f.natDegree
    (g.map t).natDegree (g.natDegree - (g.map t).natDegree) le_rfl
  have hc : (f.map t).coeff f.natDegree = 1 := by
    rw [coeff_map, hf.coeff_natDegree, map_one]
  rw [Nat.add_sub_of_le natDegree_map_le, hc, one_pow, one_mul] at h
  exact h

private theorem scale_unit {k : ℕ} (hk : 0 < k) (hl : k*p^e ≤ n) (hu : n < p^(e+1)) :
    ((denominator n / (k*p^e) : ℕ) : ZMod p) ≠ 0 := by
  have hq := pow_pos hp.out.pos e
  have hlow := (Nat.le_mul_of_pos_left (p^e) hk).trans hl
  rw [Ne, ZMod.natCast_eq_zero_iff, show denominator n = bandLCM n from rfl,
    prime_dvd_quotient_iff_not_pow_dvd hp.out (dvd_bandLCM _ _ hq hlow)
      (prime_pow_not_dvd_bandLCM hp.out (by omega) hu) (dvd_bandLCM _ _ (by positivity) hl)]
  exact not_not.mpr (dvd_mul_left _ _)

private theorem first_map (he : 0 < e) (hl : p^e ≤ n) (hu : n < 2*p^e) :
    (integralPoly n (denominator n)).map (Int.castRingHom (ZMod p)) =
      C ((denominator n / p^e : ℕ) : ZMod p) * X^(p^e) := by
  have hq := pow_pos hp.out.pos e
  have hmax : ¬p^(e+1) ∣ bandLCM n := by
    apply prime_pow_not_dvd_bandLCM hp.out (by omega)
    rw [pow_succ, mul_comm]
    exact hu.trans_le (Nat.mul_le_mul_right _ hp.out.two_le)
  have hD := dvd_bandLCM _ _ hq hl
  have hz := (ZMod.natCast_eq_zero_iff _ p).mpr ((dvd_pow_self p he.ne').trans hD)
  rw [show denominator n = bandLCM n from rfl]
  simp only [integralPoly, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_C,
    Polynomial.map_mul, Polynomial.map_X, Polynomial.map_pow]
  simp only [map_natCast]
  change C ((bandLCM n : ℕ) : ZMod p) +
    (∑ i ∈ Finset.range n, C ((bandLCM n / (i+1) : ℕ) : ZMod p) * X^(i+1)) =
      C ((bandLCM n / p^e : ℕ) : ZMod p) * X^(p^e)
  rw [hz, C_0, zero_add, Finset.sum_eq_single_of_mem (p^e-1) (Finset.mem_range.mpr (by omega))]
  · rw [Nat.sub_add_cancel hq]
  intro i hi hne
  have hi' : i+1 ≤ n := Finset.mem_range.mp hi
  have hi0 : ((bandLCM n / (i+1) : ℕ) : ZMod p) = 0 := by
    rw [ZMod.natCast_eq_zero_iff, prime_dvd_quotient_iff_not_pow_dvd hp.out hD hmax
      (dvd_bandLCM _ _ (by omega) hi')]
    intro hd
    have := Nat.eq_of_dvd_of_lt_two_mul (Nat.succ_ne_zero i) hd (hi'.trans_lt hu)
    omega
  rw [hi0, C_0, zero_mul]

private theorem first_residue (hd : 2 < d) (he : 0 < e)
    (hl : p^e ≤ n) (hu : n < 2*p^e) :
    (actual n d : ZMod p) = ((denominator n / p^e : ℕ) : ZMod p)^d.totient := by
  have hmax : n < p^(e+1) := by
    rw [pow_succ, mul_comm]
    exact hu.trans_le (Nat.mul_le_mul_right _ hp.out.two_le)
  have hunit := scale_unit (by decide : 0 < 1) (by simpa using hl : 1*p^e ≤ n) hmax
  rw [one_mul] at hunit
  unfold actual
  rw [cast_resultant _ _ (cyclotomic.monic _ _), map_cyclotomic, first_map he hl hu,
    natDegree_C_mul hunit, natDegree_X_pow, resultant_C_mul_right,
    resultant_X_pow_right _ _ _ le_rfl, natDegree_cyclotomic, cyclotomic_coeff_zero _ (by omega),
    ((Nat.totient_even hd).mul_right _).neg_one_pow, one_pow, mul_one, mul_one]

/-- All the conductors have the same scalar before raising it to φ(d).
The equality includes the case p divides d and the case of a zero residue. -/
theorem second_residue (hd : 2 < d) (hp3 : 3 ≤ p) (he : 0 < e)
    (hl : 2*p^e ≤ n) (hu : n < 3*p^e) :
    (actual n d : ZMod p) =
      ((denominator n / (2*p^e) : ℕ) : ZMod p)^d.totient * (atom d : ZMod p) := by
  have hmax : n < p^(e+1) := by
    rw [pow_succ, mul_comm]
    exact hu.trans_le (Nat.mul_le_mul_right _ hp3)
  let c := ((denominator n / (2*p^e) : ℕ) : ZMod p)
  have hc : c ≠ 0 := scale_unit (by decide) hl hmax
  let f := cyclotomic d (ZMod p)
  let g : (ZMod p)[X] := C c * (X * (X - C (-2)))
  have hg : g.leadingCoeff = c := by
    unfold g
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_mul, leadingCoeff_X,
      leadingCoeff_X_sub_C, one_mul, mul_one]
  have hm := secondBandIntegral_map he hl hu (dvd_bandLCM n)
    (prime_pow_not_dvd_bandLCM hp.out (by omega) hmax)
  have hxy : f.resultant (X * (X - C (-2))) f.natDegree 2 = (atom d : ZMod p) := by
    have hx := resultant_X_pow_right f f.natDegree 1 le_rfl
    rw [pow_one, mul_one, pow_one] at hx
    have h := resultant_mul_right f X (X - C (-2)) f.natDegree le_rfl
    rw [natDegree_X, natDegree_X_sub_C, hx, resultant_X_sub_C_right _ _ _ le_rfl] at h
    unfold f at h
    rw [natDegree_cyclotomic, (Nat.totient_even hd).neg_one_pow,
      cyclotomic_coeff_zero _ (by omega), one_mul, one_mul, one_mul, ← cast_atom hd] at h
    simpa only [f, natDegree_cyclotomic] using h
  unfold actual
  rw [cast_resultant _ _ (cyclotomic.monic _ _), map_cyclotomic]
  change f.resultant ((bandIntegral n (bandLCM n)).map (Int.castRingHom (ZMod p))) = _
  rw [hm]
  change f.resultant (g^(p^e)) = _
  rw [resultant_pow_right _ _ _ _ le_rfl (by rw [hg]; exact pow_ne_zero _ hc), ZMod.pow_card_pow]
  have hdeg : g.natDegree = 2 := by
    rw [show g = C c * (X * (X - C (-2))) from rfl, natDegree_C_mul hc,
      natDegree_mul X_ne_zero (X_sub_C_ne_zero _), natDegree_X, natDegree_X_sub_C]
  rw [hdeg, show g = C c * (X * (X - C (-2))) from rfl, resultant_C_mul_right, hxy]
  simp only [f, natDegree_cyclotomic, c]

end Residues

/-- Finite prime supply on the indicated band, up to a prescribed height.
Allowing powers makes a direct finite check possible as well. -/
def Tests (n B j : ℕ) : Prop :=
  ∀ a : ℤ, a.natAbs ≤ 3^B → ¬IsSquare a →
    ∃ p e : ℕ, p.Prime ∧ 3 ≤ p ∧ 0 < e ∧ j*p^e ≤ n ∧ n < (j+1)*p^e ∧
      ¬IsSquare (a : ZMod p)

variable {s : Finset ℕ}

/-- A single negative residue suffices for the actual product. -/
theorem detect (hs : ∀ d ∈ s, 2 < d) {e : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (he : 0 < e) (hl : 2*p^e ≤ n) (hu : n < 3*p^e)
    (h : ¬IsSquare ((∏ d ∈ s, atom d : ℕ) : ZMod p)) :
    ¬IsSquare (∏ d ∈ s, actual n d) := by
  let : Fact p.Prime := ⟨hp⟩
  have hmax : n < p^(e+1) := by
    rw [pow_succ, mul_comm]
    exact hu.trans_le (Nat.mul_le_mul_right _ hp3)
  let c := ((denominator n / (2*p^e) : ℕ) : ZMod p)
  have hc : c ≠ 0 := scale_unit (by decide) hl hmax
  have eq : ((∏ d ∈ s, actual n d : ℤ) : ZMod p) =
      (∏ d ∈ s, c^d.totient) * (∏ d ∈ s, atom d : ℕ) := by
    rw [Int.cast_prod, Nat.cast_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun d hd => second_residue (hs d hd) hp3 he hl hu)
  have hsquare := Finset.isSquare_prod (s := s) (fun d : ℕ => c^d.totient) fun d hd => (Nat.totient_even (hs d hd)).isSquare_pow c
  have hnz : ∏ d ∈ s, c^d.totient ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => pow_ne_zero _ hc)
  intro hsq
  have h' : IsSquare ((∏ d ∈ s, actual n d : ℤ) : ZMod p) :=
    hsq.map (Int.castRingHom (ZMod p))
  rw [eq] at h'
  have hx := hsquare.inv.mul h'
  rw [← mul_assoc, inv_mul_cancel₀ hnz, one_mul] at hx
  exact h hx

/-- Uniform independence for any collection of odd indices with bounded
total totient. Every subproduct uses the same degree n. -/
theorem nonsquare (hg : MersenneInput) (h₂ : Tests n B 2) (hne : s.Nonempty)
    (hs : ∀ d ∈ s, 2 < d ∧ Odd d) (hb : ∑ d ∈ s, d.totient ≤ B) :
    ¬IsSquare (∏ d ∈ s, actual n d) := by
  have hsize : ∏ d ∈ s, atom d ≤ 3^B := by
    apply le_trans (Finset.prod_le_prod (fun d hd => atom_bound (hs d hd).1))
    rw [Finset.prod_pow_eq_pow_sum]
    exact Nat.pow_le_pow_right (by decide) hb
  obtain ⟨p, e, hp, hp3, he, hl, hu, ht⟩ :=
    h₂ (↑(∏ d ∈ s, atom d)) (by simpa using hsize)
      (mt Int.isSquare_natCast_iff.mp (independent hg hne hs))
  apply detect (fun d hd => (hs d hd).1) hp hp3 he hl hu
  simpa only [Int.cast_natCast] using ht

/-- If a representative of the actual squareclass has small height,
first-band primes force that representative to be a square. -/
theorem small_square (h₁ : Tests n B 1) (hs : ∀ d ∈ s, 2 < d)
    {a z : ℤ} (ha : a.natAbs ≤ 3^B) (hz : ∏ d ∈ s, actual n d = a*z^2) :
    IsSquare a := by
  by_contra h
  obtain ⟨p, e, hp, hp3, he, hl, hu, ht⟩ := h₁ a ha h
  let : Fact p.Prime := ⟨hp⟩
  rw [one_mul] at hl
  have hmax : n < p^(e+1) := by
    rw [pow_succ, mul_comm]
    exact hu.trans_le (Nat.mul_le_mul_right _ hp.two_le)
  let c := ((denominator n / p^e : ℕ) : ZMod p)
  have hc : c ≠ 0 := by
    simpa only [one_mul] using scale_unit (by decide : 0 < 1) (by simpa using hl : 1*p^e ≤ n) hmax
  have eq : (a : ZMod p) * (z : ZMod p)^2 = ∏ d ∈ s, c^d.totient := by
    rw [← Int.cast_pow, ← Int.cast_mul, ← hz, Int.cast_prod]
    exact Finset.prod_congr rfl (fun d hd => first_residue (hs d hd) he hl hu)
  have hnz : (z : ZMod p)^2 ≠ 0 := right_ne_zero_of_mul (eq.symm ▸
    (Finset.prod_ne_zero_iff.mpr (fun _ _ => pow_ne_zero _ hc) :
      ∏ d ∈ s, c^d.totient ≠ 0))
  have hsq : IsSquare ((a : ZMod p) * (z : ZMod p)^2) := by
    rw [eq]
    exact Finset.isSquare_prod _ (fun d hd => (Nat.totient_even (hs d hd)).isSquare_pow c)
  have hx := hsq.mul (IsSquare.sq (z : ZMod p)).inv
  rw [mul_assoc, mul_inv_cancel₀ hnz, mul_one] at hx
  exact ht hx

/-- This rules out small representatives of either sign, so in particular
the squarefree kernel of the absolute product exceeds 3^B. -/
theorem large_kernel (h₁ : Tests n B 1) (hs : ∀ d ∈ s, 2 < d)
    (hn : ¬IsSquare (∏ d ∈ s, actual n d))
    {a z : ℤ} (hz : ∏ d ∈ s, actual n d = a*z^2) : 3^B < a.natAbs := by
  by_contra! ha
  apply hn
  rw [hz]
  exact (small_square h₁ hs ha hz).mul (IsSquare.sq _)

private theorem common_part {u v : ℕ} (hu : u ≠ 0) (h : IsSquare (u*v)) :
    ∃ a x y : ℕ, Squarefree a ∧ u = a*x^2 ∧ v = a*y^2 := by
  obtain ⟨x, a, hx, ha⟩ := exists_sq_mul_squarefree u
  have hx0 : x ≠ 0 := by
    intro h0
    apply hu
    simpa only [h0, zero_pow (by decide : 2 ≠ 0), zero_mul] using hx.symm
  have hsq : IsSquare (a*v) := by
    apply Rat.isSquare_natCast_iff.mp
    have h' := (Rat.isSquare_natCast_iff.mpr h).div (IsSquare.sq (x : ℚ))
    rw [← hx, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, mul_assoc, mul_div_cancel_left₀ _
      (pow_ne_zero 2 (by exact_mod_cast hx0 : (x : ℚ) ≠ 0)), ← Nat.cast_mul] at h'
    exact h'
  obtain ⟨b, hb⟩ := hsq
  obtain ⟨y, rfl⟩ := (ha.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    (show a ∣ b^2 from ⟨v, by rw [pow_two, hb]⟩)
  refine ⟨a, x, y, ha, by rw [mul_comm, hx], ?_⟩
  apply mul_left_cancel₀ ha.ne_zero
  rw [hb]
  ring

open TruncatedLogConductorProduct

private theorem odd_indices {m : ℕ} (ho : Odd m) (hs : s ⊆ (m^2).divisors.erase 1) :
    ∀ i ∈ s, 2 < i ∧ Odd i := by
  intro i hi
  obtain ⟨hi1, hid⟩ := Finset.mem_erase.mp (hs hi)
  have hodd : Odd i := (ho.pow (n := 2)).of_dvd_nat (Nat.mem_divisors.mp hid).1
  exact ⟨by have := Nat.odd_iff.mp hodd; omega, hodd⟩

/-- A first-band height test works with *any* certificate that the partial
product is nonsquare, even for indices outside the totient budget. -/
theorem overlap_of_nonsquare {m : ℕ} (ho : Odd m) (h₁ : Tests (m^2) B 1)
    (hs : s ⊆ (m^2).divisors.erase 1) (hn : ¬IsSquare (∏ d ∈ s, actual (m^2) d))
    (hsq : IsSquare (truncatedLog (m^2)).discr) :
    ∃ a x y : ℕ, Squarefree a ∧ 3^B < a ∧
      (∏ d ∈ s, actual (m^2) d).natAbs = a*x^2 ∧
      (∏ d ∈ (m^2).divisors.erase 1 \ s, actual (m^2) d).natAbs = a*y^2 := by
  have hall (i) (hi : i ∈ s) : 2 < i := (odd_indices ho hs i hi).1
  let u := ∏ d ∈ s, actual (m^2) d
  let v := ∏ d ∈ (m^2).divisors.erase 1 \ s, actual (m^2) d
  have hu : u.natAbs ≠ 0 := by
    intro h
    apply hn
    change IsSquare u
    rw [Int.natAbs_eq_zero.mp h]
    exact IsSquare.zero
  have hf : u*v = conductorProduct (m^2) := by
    rw [mul_comm]
    exact Finset.prod_sdiff hs
  have hv : IsSquare (u.natAbs * v.natAbs) := by
    rw [← Int.natAbs_mul, hf]
    obtain ⟨w, hw⟩ := Rat.isSquare_intCast_iff.mp
      (conductorProduct_isSquare_of_discr_isSquare (pow_two m) ho hsq)
    exact ⟨w.natAbs, by rw [hw, Int.natAbs_mul]⟩
  obtain ⟨a, x, y, ha, hx, hy⟩ := common_part hu hv
  refine ⟨a, x, y, ha, ?_, hx, hy⟩
  rcases Int.natAbs_eq_iff.mp hx with h | h
  · simpa using large_kernel h₁ hall hn (a := (a : ℤ)) (z := (x : ℤ))
      (by simpa only [Nat.cast_mul, Nat.cast_pow] using h)
  · simpa using large_kernel h₁ hall hn (a := -(a : ℤ)) (z := (x : ℤ))
      (by simpa only [Nat.cast_mul, Nat.cast_pow, neg_mul] using h)

/-- A square discriminant would force a large *common squarefree part*
across every nonempty cut of bounded total totient, at the given root. -/
theorem overlap {m : ℕ} (ho : Odd m) (hg : MersenneInput)
    (h₁ : Tests (m^2) B 1) (h₂ : Tests (m^2) B 2)
    (hne : s.Nonempty) (hs : s ⊆ (m^2).divisors.erase 1)
    (hb : ∑ d ∈ s, d.totient ≤ B) (hsq : IsSquare (truncatedLog (m^2)).discr) :
    ∃ a x y : ℕ, Squarefree a ∧ 3^B < a ∧
      (∏ d ∈ s, actual (m^2) d).natAbs = a*x^2 ∧
      (∏ d ∈ (m^2).divisors.erase 1 \ s, actual (m^2) d).natAbs = a*y^2 := by
  exact overlap_of_nonsquare ho h₁ hs (nonsquare hg h₂ hne (odd_indices ho hs) hb) hsq

/-- Take *all* nontrivial divisors of an odd t dividing m². This does not
use MersenneInput. The test of the cumulative atom only needs base two. -/
theorem cofactor_overlap {m t : ℕ} (ho : Odd m) (ht : 2 < t) (hd : t ∣ m^2)
    (h₁ : Tests (m^2) B 1) (h₂ : Tests (m^2) B 2)
    (hb : 2^t + 1 ≤ 3 * 3^B) (hsq : IsSquare (truncatedLog (m^2)).discr) :
    ∃ a x y : ℕ, Squarefree a ∧ 3^B < a ∧
      (∏ d ∈ t.divisors.erase 1, actual (m^2) d).natAbs = a*x^2 ∧
      (∏ d ∈ (m^2).divisors.erase 1 \ t.divisors.erase 1, actual (m^2) d).natAbs = a*y^2 := by
  let s := t.divisors.erase 1
  have hs : s ⊆ (m^2).divisors.erase 1 := by
    intro i hi
    obtain ⟨hne, hi⟩ := Finset.mem_erase.mp hi
    exact Finset.mem_erase.mpr ⟨hne, Nat.mem_divisors.mpr
      ⟨(Nat.mem_divisors.mp hi).1.trans hd, pow_ne_zero _ ho.pos.ne'⟩⟩
  apply overlap_of_nonsquare ho h₁ hs _ hsq
  let a := ∏ d ∈ s, atom d
  have ha : 3*a = 2^t + 1 := by
    have he : atom 1 = 3 := by norm_num [atom, cyclotomic_one]
    have hp := all_atoms ((ho.pow (n := 2)).of_dvd_nat hd)
    rw [← Finset.mul_prod_erase _ _ (Nat.mem_divisors.mpr ⟨one_dvd t, by omega⟩), he] at hp
    exact hp
  have hn : ¬IsSquare a := by
    rintro ⟨z, hz⟩
    have hmod : (3 : ZMod 4) * ((z : ZMod 4)*z) = 1 := by
      have hz' := congrArg (fun x : ℕ => (x : ZMod 4)) ha
      simp only [hz, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_add,
        Nat.cast_one] at hz'
      have h0 : (2 : ZMod 4)^t = 0 :=
        pow_eq_zero_of_le (by omega : 2 ≤ t) (by decide)
      rwa [h0, zero_add] at hz'
    exact (show ∀ x : ZMod 4, 3 * (x*x) ≠ 1 by decide) _ hmod
  obtain ⟨p, e, hp, hp3, he, hl, hu, ht'⟩ :=
    h₂ a (by simpa using (show a ≤ 3^B by omega))
      (mt Int.isSquare_natCast_iff.mp hn)
  apply detect (fun d hd' => (odd_indices ho hs d hd').1) hp hp3 he hl hu
  simpa only [Int.cast_natCast] using ht'

end Yamamura.Research.MixedDivisors
