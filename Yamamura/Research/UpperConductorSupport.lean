module

public import Yamamura.Research.UpperProductEnergy
public import Yamamura.Research.ClearedTruncatedLog
public import Yamamura.Research.TruncatedLogConductorProduct
public import Yamamura.Research.OddSquareGalois
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.GroupTheory.Exponent
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.NumberTheory.Divisors
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Yamamura.Research.SecondBandCoefficients
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Upper conductors with a large divisor in the degree

The leading reduction and factor extraction below are adapted from the opening
of HarmonicOrbitJets.lean at 3a210c7a4fa6ecbfb98984cfcefbfcc0c409aafe (#986).
They are kept local to avoid importing the separate auxiliary polynomial project.
-/

@[expose] public section
namespace Yamamura.Research.UpperConductorSupport

open Polynomial ClearedTruncatedLog UpperProductEnergy

section Local
variable {p n d e j : ℕ} [Fact p.Prime]

/-- The factor left after removing the zero root from the short logarithm. -/
private noncomputable def core (p j : ℕ) [Fact p.Prime] : (ZMod p)[X] :=
  ∑ i ∈ Finset.range j, C (((i + 1 : ℕ) : ZMod p)⁻¹) * X ^ i

private theorem core_degree (hj : 0 < j) :
    core p j ≠ 0 ∧ (core p j).natDegree < j := by
  constructor
  · have h : (core p j).coeff 0 = 1 := by
      rw [core, finsetSum_coeff]
      simp [hj]
    intro hz
    simp [hz] at h
  · suffices (core p j).natDegree ≤ j - 1 by omega
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [core, finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i hi
    have := Finset.mem_range.mp hi
    rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]

/-- No restriction to a bounded list of leading digits. -/
private theorem leading_reduction (he : 0 < e) (hl : p ^ e ≤ n) (hu : n < p ^ (e + 1))
    (hj : j = n / p ^ e) :
    ∃ c : ZMod p, c ≠ 0 ∧
      (integralPoly n (denominator n)).map (algebraMap ℤ (ZMod p)) =
        C c * (core p j * X) ^ (p ^ e) := by
  classical
  have hp : p.Prime := Fact.out
  let L := denominator n
  let t := p ^ e
  have ht : 0 < t := Nat.pow_pos hp.pos
  have hdiv : ∀ k, 0 < k → k ≤ n → k ∣ L := dvd_bandLCM n
  have hmax : ¬ p ^ (e+1) ∣ L := prime_pow_not_dvd_bandLCM hp (by omega) hu
  have htL : t ∣ L := hdiv t ht hl
  have hlt : j < p := by
    rw [hj, Nat.div_lt_iff_lt_mul ht, mul_comm]
    rwa [pow_succ] at hu
  have hz : (L : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr ((dvd_pow_self p he.ne').trans htL)
  refine ⟨(L / t : ℕ), ?_, ?_⟩
  · rw [ne_eq, ZMod.natCast_eq_zero_iff, prime_dvd_quotient_iff_not_pow_dvd hp htL hmax htL]
    exact not_not.mpr (dvd_refl t)
  change (integralPoly n L).map _ = _
  have mapC (a : ℕ) : (C (a : ℤ)).map (algebraMap ℤ (ZMod p)) =
      C (a : ZMod p) := by rw [Polynomial.map_C, map_natCast]
  rw [integralPoly, Polynomial.map_add, mapC, hz, C_0, zero_add, Polynomial.map_sum]
  simp only [Polynomial.map_mul, mapC, Polynomial.map_pow, Polynomial.map_X]
  let S := (Finset.range n).filter fun i => t ∣ i + 1
  have hs : S ⊆ Finset.range n := Finset.filter_subset _ _
  rw [← Finset.sum_subset hs (by
    intro i hi hi'
    have hnot : ¬ t ∣ i + 1 := fun h => hi' (Finset.mem_filter.mpr ⟨hi, h⟩)
    have hz' : ((L / (i+1) : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr
        ((prime_dvd_quotient_iff_not_pow_dvd hp htL hmax
          (hdiv (i+1) (by omega) (Finset.mem_range.mp hi))).mpr hnot)
    rw [hz', C_0, zero_mul])]
  rw [core, Finset.sum_mul, sum_pow_char_pow, Finset.mul_sum]
  symm
  have hidx (i : ℕ) (hi : i ∈ Finset.range j) : (i+1)*t ≤ n :=
    (Nat.le_div_iff_mul_le ht).mp (hj ▸ (Finset.mem_range.mp hi : i+1 ≤ j))
  have hpos (i : ℕ) : 0 < (i+1)*t := Nat.mul_pos (Nat.succ_pos _) ht
  refine Finset.sum_bij (fun i _ => (i+1)*t-1) ?_ ?_ ?_ ?_
  · intro i hi
    have := hpos i
    have := hidx i hi
    rw [Finset.mem_filter, Finset.mem_range, Nat.sub_add_cancel (hpos i)]
    exact ⟨by omega, dvd_mul_left _ _⟩
  · intro i _ k _ h
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right ht
      (show (i+1)*t = (k+1)*t by have := hpos i; have := hpos k; omega))
  · intro k hk
    obtain ⟨hkn, b, hb⟩ := Finset.mem_filter.mp hk
    rw [Finset.mem_range] at hkn
    rw [mul_comm] at hb
    have hb0 : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hb)
    refine ⟨b-1, Finset.mem_range.mpr ?_, ?_⟩
    · have : b ≤ j := by rw [hj, Nat.le_div_iff_mul_le ht]; omega
      omega
    · rw [Nat.sub_add_cancel hb0, ← hb, Nat.add_sub_cancel]
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    have hcop : ((i+1 : ℕ) : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      exact fun hd => (by have := Nat.le_of_dvd (Nat.succ_pos i) hd; omega)
    have hL : L / t = L / ((i+1)*t) * (i+1) := by
      apply Nat.eq_of_mul_eq_mul_right ht
      rw [Nat.div_mul_cancel htL, mul_assoc,
        Nat.div_mul_cancel (hdiv _ (hpos i) (hidx _ hi))]
    have hC : ((L / t : ℕ) : ZMod p) * ((i+1 : ℕ) : ZMod p)⁻¹ =
        ((L / ((i+1)*t) : ℕ) : ZMod p) := by
      rw [hL, Nat.cast_mul, mul_inv_cancel_right₀ hcop]
    rw [Nat.sub_add_cancel (hpos i), mul_assoc, ← pow_succ, mul_pow, ← C_pow,
      ZMod.pow_card_pow, ← pow_mul, ← mul_assoc, ← C_mul, hC]

/-- A local factor of a genuine integral resultant. The power of Frobenius,
the extraneous factor X and the padding in the Sylvester matrix are removed. -/
private theorem actual_factor (hd : 1 < d) (hpd : p.Coprime d) (he : 0 < e)
    (hl : p ^ e ≤ n) (hu : n < p ^ (e + 1)) (hj : j = n / p ^ e)
    (hr : (p : ℤ) ∣ (cyclotomic d ℤ).resultant (integralPoly n (denominator n))) :
    ∃ Q : (ZMod p)[X], Irreducible Q ∧ Q ∣ cyclotomic d (ZMod p) ∧
      Q ∣ core p j ∧ Q.natDegree = orderOf (ZMod.unitOfCoprime p hpd) := by
  classical
  let A := integralPoly n (denominator n)
  let B := A.map (algebraMap ℤ (ZMod p))
  let F := cyclotomic d (ZMod p)
  have hf : F ≠ 0 := cyclotomic_ne_zero _ _
  have hpad : F.resultant B F.natDegree A.natDegree = 0 := by
    have h : algebraMap ℤ (ZMod p) ((cyclotomic d ℤ).resultant A) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hr
    rw [← resultant_map_map, map_cyclotomic, natDegree_cyclotomic] at h
    simpa only [F, natDegree_cyclotomic] using h
  have hzero : F.resultant B = 0 := by
    have hm : F.Monic := cyclotomic.monic _ _
    have := resultant_add_right_deg F B F.natDegree B.natDegree
      (A.natDegree - B.natDegree) le_rfl
    rw [Nat.add_sub_of_le (show B.natDegree ≤ A.natDegree from natDegree_map_le),
      hm.coeff_natDegree, one_pow, one_mul, hpad] at this
    exact this.symm
  have hnc := (resultant_eq_zero_iff.mp hzero).2
  have hng : ¬ IsUnit (EuclideanDomain.gcd F B) :=
    fun h => hnc (EuclideanDomain.gcd_isUnit_iff.mp h)
  obtain ⟨Q, hQ, hg⟩ := WfDvdMonoid.exists_irreducible_factor hng
    (ne_zero_of_dvd_ne_zero hf (EuclideanDomain.gcd_dvd_left _ _))
  have hF := hg.trans (EuclideanDomain.gcd_dvd_left F B)
  have hB := hg.trans (EuclideanDomain.gcd_dvd_right F B)
  refine ⟨Q, hQ, hF, ?_, ?_⟩
  · obtain ⟨c, hc, hc'⟩ := leading_reduction he hl hu hj
    change B = _ at hc'
    rw [hc'] at hB
    rcases hQ.prime.dvd_mul.mp hB with h | h
    · exact (hQ.not_isUnit (isUnit_of_dvd_unit h (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)))).elim
    rcases hQ.prime.dvd_mul.mp (hQ.prime.dvd_of_dvd_pow h) with h | h
    · exact h
    have h0 := X_dvd_iff.mp ((hQ.dvd_symm irreducible_X h).trans hF)
    rw [show F = cyclotomic d (ZMod p) from rfl, cyclotomic_coeff_zero _ hd] at h0
    exact (one_ne_zero h0).elim
  · simpa using natDegree_of_dvd_cyclotomic_of_irreducible (K := ZMod p) (p := p)
      (f := 1) (by simp) hpd hF hQ

private theorem actual_order_lt (hd : 1 < d) (hpd : p.Coprime d) (he : 0 < e)
    (hl : p ^ e ≤ n) (hu : n < p ^ (e + 1))
    (hr : (p : ℤ) ∣ (cyclotomic d ℤ).resultant (integralPoly n (denominator n))) :
    orderOf (ZMod.unitOfCoprime p hpd) < n / p ^ e := by
  obtain ⟨Q, _, _, hQ, hdeg⟩ := actual_factor hd hpd he hl hu rfl hr
  have h := core_degree (p := p) (Nat.div_pos hl (Nat.pow_pos (Fact.out : p.Prime).pos))
  rw [← hdeg]
  exact (natDegree_le_of_dvd hQ h.1).trans_lt h.2

end Local

open Finset

/-- An actual prime divisor of an upper conductor. The degree may vary. -/
def Occurs (q C p : ℕ) : Prop :=
  p.Prime ∧ ∃ n d : ℕ, p ≤ n ∧ n ≤ C * q ^ 2 ∧ q ^ 2 ∣ d ∧ d ∣ n ∧
    (p : ℤ) ∣ (cyclotomic d ℤ).resultant (integralPoly n (denominator n))

/-- Only the unweighted short sums are required. -/
def IntervalBound (q K : ℕ) : Prop :=
  ∀ U : ℕ, 0 < U → 4 * U ≤ q ^ 2 → ∃ B : ℕ, B * q ≤ K * U ∧
    ∀ l : ℕ, l.Prime → U < l → l ≤ 2 * U → ShortSum l (4 * U ^ 2 / q ^ 2) B

private lemma order_down {p d Q : ℕ} [NeZero d] (hd : Q ∣ d) (hc : p.Coprime d) :
    orderOf (p : ZMod Q) ≤ orderOf (ZMod.unitOfCoprime p hc) := by
  apply Nat.le_of_dvd (orderOf_pos _)
  apply orderOf_dvd_of_pow_eq_one
  have hpow := congrArg (fun u : (ZMod d)ˣ => ZMod.castHom hd (ZMod Q) u.val)
    (pow_orderOf_eq_one (ZMod.unitOfCoprime p hc))
  simpa only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, map_pow, map_natCast,
    Units.val_one, map_one] using hpow

/-- Pass from an upper conductor to the order modulo the chosen square.
The possible prime divisors of the cofactor and of the base are set aside. -/
theorem order_budget {q C p : ℕ} (hq : 1 < q) (hh : Occurs q C p)
    (hC : C < p) (hnd : ¬p ∣ q) :
    let f := orderOf (p : ZMod (q ^ 2))
    f ∈ (q ^ 2).totient.divisors ∧ f < p ∧ f * p ≤ C * q ^ 2 := by
  obtain ⟨hp,n,d,hpn,hn,hqd,hdn,hr⟩ := hh
  let : Fact p.Prime := ⟨hp⟩
  have hnpos := hp.pos.trans_le hpn
  have hqpos : 0 < q := by omega
  let : NeZero (q ^ 2) := ⟨by positivity⟩
  have hcop := (hp.coprime_iff_not_dvd.mpr hnd).pow_right 2
  have hdpos := Nat.pos_of_dvd_of_pos hdn hnpos
  have hd : 1 < d := lt_of_lt_of_le (one_lt_pow₀ hq (by decide : (2:ℕ) ≠ 0))
    (Nat.le_of_dvd hdpos hqd)
  have hpd : p.Coprime d := by
    obtain ⟨k,hk⟩ := hqd
    rw [hk]
    apply hcop.mul_right
    apply hp.coprime_iff_not_dvd.mpr
    intro hpk
    have hkc : k ≤ C := by
      apply Nat.le_of_mul_le_mul_left _ (pow_pos hqpos 2)
      rw [← hk, mul_comm _ C]
      exact (Nat.le_of_dvd hnpos hdn).trans hn
    have hkpos : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp [hk] at hdpos)
    exact (not_lt_of_ge ((Nat.le_of_dvd hkpos hpk).trans hkc)) hC
  let e := Nat.log p n
  have he := Nat.log_pos hp.one_lt hpn
  have hl := Nat.pow_log_le_self p hnpos.ne'
  have hu := Nat.lt_pow_succ_log_self hp.one_lt n
  have hlt := actual_order_lt hd hpd he hl hu hr
  let : NeZero d := ⟨hdpos.ne'⟩
  have hsmall := (order_down hqd hpd).trans_lt hlt
  have hpe : 0 < p ^ e := pow_pos hp.pos _
  dsimp only
  refine ⟨Nat.mem_divisors.mpr ⟨?_, (Nat.totient_pos.mpr (pow_pos hqpos 2)).ne'⟩,
    hsmall.trans ?_, ?_⟩
  · have h := orderOf_dvd_card (x := ZMod.unitOfCoprime p hcop)
    rw [← orderOf_units, ZMod.coe_unitOfCoprime, ZMod.card_units_eq_totient] at h
    exact h
  · rw [Nat.div_lt_iff_lt_mul hpe, mul_comm, ← pow_succ]
    exact hu
  · have hp' : p ≤ p ^ e := by simpa using Nat.pow_le_pow_right hp.pos he
    exact (Nat.mul_le_mul hsmall.le hp').trans ((Nat.div_mul_le_self n _).trans hn)

section Units

/-- Index of a largest cyclic subgroup of the unit group, for positive Q. -/
noncomputable def unitIndex (Q : ℕ) : ℕ :=
  Q.totient / Monoid.exponent (ZMod Q)ˣ

variable {Q : ℕ} [NeZero Q]

private lemma index_mul :
    unitIndex Q * Monoid.exponent (ZMod Q)ˣ = Q.totient := by
  apply Nat.div_mul_cancel
  rw [← ZMod.card_units_eq_totient]
  exact Group.exponent_dvd_card

private lemma index_pos : 0 < unitIndex Q := by
  have hp := Nat.totient_pos.mpr (NeZero.pos Q)
  rw [← index_mul] at hp
  exact Nat.pos_of_mul_pos_right hp

theorem index_cyclic [IsCyclic (ZMod Q)ˣ] : unitIndex Q = 1 := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod Q)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at hg
  have hd := Monoid.order_dvd_exponent g
  rw [hg] at hd
  have he := Group.exponent_dvd_card (G := (ZMod Q)ˣ)
  rw [ZMod.card_units_eq_totient] at he
  rw [unitIndex, Nat.dvd_antisymm he hd, Nat.div_self (Nat.totient_pos.mpr (NeZero.pos Q))]

/-- Keep track of both a unit and a quotient. The f-th power of the unit
recovers the corresponding remainder, so there is no loss per prime factor. -/
theorem roots_by_index {f : ℕ} (hf : 0 < f) :
    ((univ : Finset (ZMod Q)ˣ).filter fun x => x ^ f = 1).card ≤ unitIndex Q * f := by
  obtain ⟨g,hg⟩ := Monoid.exists_orderOf_eq_exponent
    (G := (ZMod Q)ˣ) Monoid.ExponentExists.of_finite
  let T := (univ : Finset (ZMod Q)ˣ).filter fun x => x ^ f = 1
  have h : (T ×ˢ range (orderOf g)).card ≤ ((univ : Finset (ZMod Q)ˣ) ×ˢ range f).card := by
    apply card_le_card_of_injOn (fun v => (v.1 * g ^ v.2, v.2 * f / orderOf g))
    · rintro ⟨x,i⟩ hi
      refine mem_product.mpr ⟨mem_univ _, mem_range.mpr ?_⟩
      rw [Nat.div_lt_iff_lt_mul (orderOf_pos g), mul_comm f]
      exact Nat.mul_lt_mul_of_pos_right (mem_range.mp (mem_product.mp hi).2) hf
    · rintro ⟨x,i⟩ hi ⟨y,j⟩ hj h
      obtain ⟨hxy,he⟩ := Prod.mk.inj h
      have ht := congrArg (fun u : (ZMod Q)ˣ => u ^ f) hxy
      simp only [mul_pow, (mem_filter.mp (mem_product.mp hi).1).2,
        (mem_filter.mp (mem_product.mp hj).1).2, one_mul, ← pow_mul] at ht
      have hij : i = j := Nat.eq_of_mul_eq_mul_right hf (Nat.ext_div_modEq he (pow_eq_pow_iff_modEq.mp ht))
      subst j
      exact Prod.ext (mul_right_cancel hxy) rfl
  rw [card_product, card_product, card_range, card_range, card_univ, ZMod.card_units_eq_totient,
    ← index_mul, hg, mul_right_comm (unitIndex Q)] at h
  exact Nat.le_of_mul_le_mul_right h (hg ▸ orderOf_pos g)

private def roots (Q : ℕ) [NeZero Q] (f : ℕ) : Finset ℕ :=
  ((univ : Finset (ZMod Q)ˣ).filter fun x => x ^ f = 1).image fun x => x.val.val

private lemma root_count {f : ℕ} (hf : 0 < f) :
    (roots Q f).card ≤ unitIndex Q * f :=
  card_image_le.trans (roots_by_index hf)

private lemma root_mem {f p : ℕ} (hc : p.Coprime Q) (h : (p : ZMod Q) ^ f = 1) :
    p % Q ∈ roots Q f := by
  refine mem_image.mpr ⟨ZMod.unitOfCoprime p hc, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
  · exact Units.ext (by rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, h, Units.val_one])
  · exact ZMod.val_natCast Q p

/-- A common order bounds the product set up to the index of a largest cyclic subgroup. -/
theorem product_residues {P : Finset ℕ} {f : ℕ} (hf : 0 < f)
    (hp : ∀ p ∈ P, p.Coprime Q ∧ orderOf (p : ZMod Q) = f) :
    (residues P Q).card ≤ unitIndex Q * f := by
  refine le_trans (card_le_card ?_) (root_count (Q := Q) hf)
  intro x hx
  obtain ⟨⟨s,t⟩,hst,rfl⟩ := mem_image.mp hx
  obtain ⟨hsc, hs⟩ := hp s (mem_product.mp hst).1
  obtain ⟨htc, ht⟩ := hp t (mem_product.mp hst).2
  apply root_mem (hsc.mul_left htc)
  rw [Nat.cast_mul, mul_pow, ← hs, pow_orderOf_eq_one, hs, ← ht, pow_orderOf_eq_one, one_mul]

/-- Small orders may allow several representatives of the same residue. -/
private lemma few_representatives {P : Finset ℕ} {f C : ℕ} (hf : 0 < f)
    (hp : ∀ p ∈ P, p.Coprime Q ∧ orderOf (p : ZMod Q) = f ∧ f * p ≤ C * Q) :
    P.card ≤ unitIndex Q * (C + f) := by
  have hsub : P.card ≤ ((roots Q f) ×ˢ (range (C / f + 1))).card := by
    apply card_le_card_of_injOn (fun p => (p % Q, p / Q))
    · intro p h
      obtain ⟨hc, he, hw⟩ := hp p h
      refine mem_product.mpr ⟨root_mem hc (by rw [← he]; exact pow_orderOf_eq_one _),
        mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hf).mpr ?_))⟩
      rw [mul_comm _ f]
      apply Nat.le_of_mul_le_mul_right _ (NeZero.pos Q)
      rw [mul_assoc]
      exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self p Q)).trans hw
    · intro a _ b _ h
      exact Nat.ext_div_modEq (congrArg Prod.snd h) (congrArg Prod.fst h)
  rw [card_product, card_range] at hsub
  exact hsub.trans ((Nat.mul_le_mul_right _ (root_count hf)).trans
    (by rw [mul_assoc]; apply Nat.mul_le_mul_left; rw [mul_add, mul_one];
        exact Nat.add_le_add_right (Nat.mul_div_le _ _) _))

end Units

/-- Explicit loss from grouping by size and multiplicative order. -/
def limit (q C K : ℕ) : ℕ :=
  C + q.primeFactors.card + (q ^ 2).totient.divisors.card *
    ((Nat.log 2 (q ^ 2) + 1) * (16 * C + Nat.sqrt (4 * ((K + 1) * C * q))))

private lemma one_order {q C K f : ℕ}
    (hq : 1 < q) (hC : 0 < C) (hK : IntervalBound q K) (hf : 0 < f)
    (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ ¬p ∣ q ∧ orderOf (p : ZMod (q ^ 2)) = f ∧
      f < C * p ∧ f * p ≤ C * q ^ 2) :
    P.card ≤ (Nat.log 2 (q ^ 2) + 1) *
      (16 * (unitIndex (q ^ 2) * C) + Nat.sqrt (4 * ((K + 1) * (unitIndex (q ^ 2) * C) * q))) := by
  have hpos : 0 < q := by omega
  let : NeZero (q ^ 2) := ⟨by positivity⟩
  have hcop (p : ℕ) (h : p ∈ P) := ((hp p h).1.coprime_iff_not_dvd.mpr (hp p h).2.1).pow_right 2
  by_cases hs : f ≤ 4 * C
  · have hh := few_representatives (P := P) (C := C) hf
      (fun p h => ⟨hcop p h, (hp p h).2.2.1, (hp p h).2.2.2.2⟩)
    refine hh.trans (le_trans ?_ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    apply le_trans _ (Nat.le_add_right _ _)
    rw [mul_left_comm 16]
    apply Nat.mul_le_mul_left
    omega
  have short (p : ℕ) (h : p ∈ P) : 4 * p ≤ q ^ 2 := by
    apply Nat.le_of_mul_le_mul_left _ hC
    rw [← mul_assoc, mul_comm C 4]
    exact (Nat.mul_le_mul_right p (le_of_not_ge hs)).trans (hp p h).2.2.2.2
  let J := range (Nat.log 2 (q ^ 2) + 1)
  let window (j : ℕ) := P.filter fun p => 2^j < p ∧ p ≤ 2 * 2^j
  have cover : P ⊆ J.biUnion window := by
    intro p h
    have hp2 := (hp p h).1.two_le
    have hpq := short p h
    have hlow := Nat.pow_log_le_self 2 (show p - 1 ≠ 0 by omega)
    have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (p - 1)
    rw [pow_succ, mul_comm] at hh
    have hj := Nat.log_mono_right (b := 2) (show p - 1 ≤ q ^ 2 by omega)
    exact mem_biUnion.mpr ⟨Nat.log 2 (p-1), mem_range.mpr (Nat.lt_succ_of_le hj),
      mem_filter.mpr ⟨h, by omega, by omega⟩⟩
  refine (card_le_card cover).trans ?_
  rw [← card_range (Nat.log 2 (q ^ 2) + 1)]
  apply card_biUnion_le_card_mul
  intro j _
  by_cases hj : (window j).Nonempty
  · obtain ⟨r,hr⟩ := hj
    obtain ⟨hrp,hr1,_⟩ := mem_filter.mp hr
    have hqr := short r hrp
    have hw : 4 * 2 ^ j ≤ q ^ 2 := by omega
    have hfU : f * 2 ^ j ≤ C * q ^ 2 :=
      (Nat.mul_le_mul_left _ hr1.le).trans (hp r hrp).2.2.2.2
    have hfc : f ≤ C * q := by
      by_cases hrq : r ≤ q
      · exact (hp r hrp).2.2.2.1.le.trans (Nat.mul_le_mul_left C hrq)
      apply Nat.le_of_mul_le_mul_right _ hpos
      rw [mul_assoc, ← pow_two]
      exact (Nat.mul_le_mul_left _ (le_of_not_ge hrq)).trans (hp r hrp).2.2.2.2
    obtain ⟨B,hB,hchi⟩ := hK (2^j) (by positivity) hw
    have hpr (s : ℕ) (h : s ∈ window j) := (hp s (mem_filter.mp h).1).1
    have hn (s : ℕ) (h : s ∈ window j) : ¬s ∣ q ^ 2 :=
      (hpr s h).coprime_iff_not_dvd.mp (hcop s (mem_filter.mp h).1)
    have hres := product_residues (P := window j) hf (fun p h =>
      ⟨hcop p (mem_filter.mp h).1, (hp p (mem_filter.mp h).1).2.2.1⟩)
    have hb := Nat.mul_le_mul_left (unitIndex (q ^ 2)) hfU
    have hc := Nat.mul_le_mul_left (unitIndex (q ^ 2)) hfc
    rw [← mul_assoc, ← mul_assoc] at hb
    rw [← mul_assoc] at hc
    rcases square_root hpr (fun _ h => (mem_filter.mp h).2) hn hpos hw
      (fun p h => hchi p (hpr p h) (mem_filter.mp h).2.1 (mem_filter.mp h).2.2)
      hres hb hB with h|h
    · exact h.trans (Nat.le_add_right _ _)
    · refine le_trans (Nat.le_sqrt.mpr ?_) (Nat.le_add_left _ _)
      rw [← pow_two]
      exact h.trans (by nlinarith only [hc])
  · simp [not_nonempty_iff_eq_empty.mp hj]

private lemma count_orders {q C K : ℕ}
    (hq : 1 < q) (hC : 0 < C) (hK : IntervalBound q K)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ (C < p → ¬p ∣ q →
      let f := orderOf (p : ZMod (q ^ 2))
      f ∈ (q ^ 2).totient.divisors ∧ f < C * p ∧ f * p ≤ C * q ^ 2)) :
    P.card ≤ limit q (unitIndex (q ^ 2) * C) K := by
  classical
  have hpos : 0 < q := by omega
  let : NeZero (q ^ 2) := ⟨by positivity⟩
  let F := (q ^ 2).totient.divisors
  let A (f : ℕ) := P.filter fun p =>
    C < p ∧ ¬p ∣ q ∧ orderOf (p : ZMod (q ^ 2)) = f
  have cover : P ⊆ (Icc 1 C ∪ q.primeFactors) ∪ F.biUnion A := by
    intro p h
    have hp := (hP p h).1
    by_cases hpc : C < p
    · by_cases hd : p ∣ q
      · exact mem_union_left _ (mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩))
      have hb := (hP p h).2 hpc hd
      exact mem_union_right _ (mem_biUnion.mpr ⟨_,hb.1,mem_filter.mpr ⟨h,hpc,hd,rfl⟩⟩)
    exact mem_union_left _ (mem_union_left _ (mem_Icc.mpr ⟨hp.pos,le_of_not_gt hpc⟩))
  refine (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    simpa using Nat.le_mul_of_pos_left C (index_pos (Q := q ^ 2))
  · apply card_biUnion_le_card_mul
    intro f hf
    refine one_order hq hC hK (Nat.pos_of_mem_divisors hf) _ ?_
    intro p h
    obtain ⟨h,hpc,hd,he⟩ := mem_filter.mp h
    obtain ⟨_,hlt,hle⟩ := (hP p h).2 hpc hd
    rw [he] at hlt hle
    exact ⟨(hP p h).1, hd, he, hlt, hle⟩

/-- Simultaneous bound at all degrees and upper conductors, for any base q. -/
theorem support_index {q C K : ℕ}
    (hq : 1 < q) (hC : 0 < C) (hK : IntervalBound q K)
    (P : Finset ℕ) (hP : ∀ p ∈ P, Occurs q C p) :
    P.card ≤ limit q (unitIndex (q ^ 2) * C) K := by
  refine count_orders hq hC hK P (fun p h => ⟨(hP p h).1, fun hpc hd => ?_⟩)
  obtain ⟨hf,hlt,hw⟩ := order_budget hq (hP p h) hpc hd
  exact ⟨hf,hlt.trans_le (Nat.le_mul_of_pos_left _ hC),hw⟩

/-- The index disappears in particular for all powers of odd primes. -/
theorem support {q C K : ℕ} [IsCyclic (ZMod (q ^ 2))ˣ]
    (hq : 1 < q) (hC : 0 < C) (hK : IntervalBound q K)
    (P : Finset ℕ) (hP : ∀ p ∈ P, Occurs q C p) : P.card ≤ limit q C K := by
  have hpos : 0 < q := by omega
  let : NeZero (q ^ 2) := ⟨by positivity⟩
  simpa only [index_cyclic, one_mul] using support_index hq hC hK P hP

/-- At most Q/d lifts of each residue modulo d. -/
private lemma lift_order {p d Q : ℕ} (hQ : 0 < Q) (hd : d ∣ Q)
    (hc : p.Coprime Q) (hc' : p.Coprime d) :
    orderOf (p : ZMod Q) ≤ orderOf (ZMod.unitOfCoprime p hc') * (Q / d) := by
  have hdpos := Nat.pos_of_dvd_of_pos hd hQ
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

/-- At degree q², take *all* conductors with cofactor at most C, including
those missing part or all of a prime-power component. -/
def NearTop (q C p : ℕ) : Prop :=
  p.Prime ∧ p ≤ q ^ 2 ∧ ∃ d : ℕ, 1 < d ∧ d ∣ q ^ 2 ∧ q ^ 2 / d ≤ C ∧
    (p : ℤ) ∣ (cyclotomic d ℤ).resultant (integralPoly (q ^ 2) (denominator (q ^ 2)))

private lemma near_budget {q C p : ℕ} (hC : 0 < C) (h : NearTop q C p)
    (hnp : ¬p ∣ q) :
    let f := orderOf (p : ZMod (q ^ 2))
    f < C * p ∧ f * p ≤ C * q ^ 2 := by
  obtain ⟨hp,hpQ,d,hd,hdQ,hb,hr⟩ := h
  let : Fact p.Prime := ⟨hp⟩
  have hQ := hp.pos.trans_le hpQ
  let : NeZero (q ^ 2) := ⟨hQ.ne'⟩
  have hc := (hp.coprime_iff_not_dvd.mpr hnp).pow_right 2
  have hc' := hc.of_dvd_right hdQ
  have he := Nat.log_pos hp.one_lt hpQ
  have hl := Nat.pow_log_le_self p hQ.ne'
  have hu := Nat.lt_pow_succ_log_self hp.one_lt (q ^ 2)
  have hlt := actual_order_lt hd hc' he hl hu hr
  have hpe : 0 < p ^ Nat.log p (q ^ 2) := pow_pos hp.pos _
  have hf := (lift_order hQ hdQ hc hc').trans (Nat.mul_le_mul_left _ hb)
  rw [mul_comm _ C] at hf
  refine ⟨hf.trans_lt (Nat.mul_lt_mul_of_pos_left (hlt.trans ?_) hC), ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hpe, mul_comm, ← pow_succ]
    exact hu
  · have hp' : p ≤ p ^ Nat.log p (q ^ 2) := by simpa using Nat.pow_le_pow_right hp.pos he
    refine (Nat.mul_le_mul_right _ hf).trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_left C ((Nat.mul_le_mul hlt.le hp').trans (Nat.div_mul_le_self _ _))

/-- Add every prime above the root with small prime times order, even beyond
the degree. Membership in the second set needs no resultant hypothesis. -/
def TopRange (m C p : ℕ) : Prop :=
  NearTop m C p ∨
    (p.Prime ∧ m < p ∧ orderOf (p : ZMod (m ^ 2)) * p ≤ C * m ^ 2)

private lemma top_bounds {m C p : ℕ} (hC : 0 < C) (h : TopRange m C p) :
    p.Prime ∧ (¬p ∣ m →
      let f := orderOf (p : ZMod (m ^ 2))
      f < C * p ∧ f * p ≤ C * m ^ 2) := by
  rcases h with h | ⟨hp,hmp,hw⟩
  · exact ⟨h.1, near_budget hC h⟩
  refine ⟨hp, fun _ => ⟨?_,hw⟩⟩
  have hh := hw.trans_lt (Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_left hmp (by decide : 2 ≠ 0)) hC)
  rw [pow_two p, ← mul_assoc] at hh
  exact Nat.lt_of_mul_lt_mul_right hh

/-- Project the order to q² at degree (bq)². The conductor need not be
a multiple of q². The cost of the projection is a factor b² in C. -/
theorem projected_top {q b C K : ℕ} (hq : 1 < q) (hb : 0 < b) (hC : 0 < C)
    (hK : IntervalBound q K) (P : Finset ℕ) (hP : ∀ p ∈ P, TopRange (b * q) C p) :
    P.card ≤ limit q (unitIndex (q ^ 2) * (C * b ^ 2)) K := by
  have hpos : 0 < q := by omega
  let : NeZero (q ^ 2) := ⟨by positivity⟩
  apply count_orders hq (Nat.mul_pos hC (pow_pos hb 2)) hK
  intro p h
  obtain ⟨hp,hw⟩ := top_bounds hC (hP p h)
  refine ⟨hp, fun hpc hn => ?_⟩
  have hnb : ¬p ∣ b := by
    intro hd
    have hh : b ≤ b ^ 2 := by simpa using Nat.pow_le_pow_right hb (by decide : 1 ≤ 2)
    exact hpc.not_ge (((Nat.le_of_dvd hb hd).trans hh).trans (Nat.le_mul_of_pos_left _ hC))
  have hc := (hp.coprime_iff_not_dvd.mpr hn).pow_right 2
  have hbc := ((hp.coprime_iff_not_dvd.mpr hnb).mul_right
    (hp.coprime_iff_not_dvd.mpr hn)).pow_right 2
  have hdiv : q ^ 2 ∣ (b * q) ^ 2 := pow_dvd_pow_of_dvd (dvd_mul_left q b) _
  let : NeZero ((b * q) ^ 2) := ⟨by positivity⟩
  have he := order_down hdiv hbc
  rw [← orderOf_units, ZMod.coe_unitOfCoprime] at he
  have hbd := hw (fun hd => (hp.dvd_mul.mp hd).elim hnb hn)
  refine ⟨Nat.mem_divisors.mpr ⟨?_,(Nat.totient_pos.mpr (pow_pos hpos 2)).ne'⟩,
    (he.trans_lt hbd.1).trans_le (Nat.mul_le_mul_right p (Nat.le_mul_of_pos_right _ (pow_pos hb 2))),
    (Nat.mul_le_mul_right p he).trans ?_⟩
  · have hf' := orderOf_dvd_card (x := ZMod.unitOfCoprime p hc)
    rw [← orderOf_units, ZMod.coe_unitOfCoprime, ZMod.card_units_eq_totient] at hf'
    exact hf'
  · rw [mul_assoc, ← mul_pow]
    exact hbd.2

theorem near_top {q C K : ℕ} (hq : 1 < q) (hC : 0 < C) (hK : IntervalBound q K)
    (P : Finset ℕ) (hP : ∀ p ∈ P, TopRange q C p) :
    P.card ≤ limit q (unitIndex (q ^ 2) * C) K := by
  simpa only [one_pow, mul_one] using
    projected_top hq Nat.one_pos hC hK P (by simpa only [one_mul] using hP)

open TruncatedLogConductorProduct

/-- Product of all the remaining conductors evaluated at the original degree. -/
noncomputable def lower (q n : ℕ) : ℤ :=
  ∏ d ∈ n.divisors.erase 1 with ¬q ^ 2 ∣ d,
    (cyclotomic d ℤ).resultant (integralPoly n (denominator n))

/-- If a prime is outside the entire upper support, the lower valuation survives. -/
theorem survives {q C n p : ℕ} (hp : p.Prime) (hpn : p ≤ n) (hn : n ≤ C * q ^ 2)
    (hout : ¬Occurs q C p) (ho : Odd ((lower q n).natAbs.factorization p)) :
    Odd ((conductorProduct n).natAbs.factorization p) := by
  let R := fun d => (cyclotomic d ℤ).resultant (integralPoly n (denominator n))
  let V := ∏ d ∈ n.divisors.erase 1 with q ^ 2 ∣ d, R d
  have he : conductorProduct n = V * lower q n :=
    (prod_filter_mul_prod_filter_not (n.divisors.erase 1) (fun d => q ^ 2 ∣ d) R).symm
  have hv : ¬p ∣ V.natAbs := by
    intro h
    have hi : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    obtain ⟨d,hd,hdiv⟩ := (hi.dvd_finsetProd_iff R).mp (Int.natCast_dvd.mpr h)
    obtain ⟨hd',hqd⟩ := mem_filter.mp hd
    exact hout ⟨hp,n,d,hpn,hn,hqd,(Nat.mem_divisors.mp (mem_erase.mp hd').2).1,hdiv⟩
  have hv' : V.natAbs ≠ 0 := fun h => hv (h.symm ▸ dvd_zero p)
  have hl : (lower q n).natAbs ≠ 0 := by
    intro hz
    simp [hz] at ho
  rwa [he, Int.natAbs_mul, Nat.factorization_mul hv' hl, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hv, zero_add]

/-- A family can use one common admissible prime power `q`. Each counted prime
only needs an odd lower valuation at one member of the family. -/
theorem family {q C K : ℕ} [IsCyclic (ZMod (q ^ 2))ˣ]
    (hq : 1 < q) (hC : 0 < C) (hK : IntervalBound q K)
    (S P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ ∃ m ∈ S, 3 ≤ m ∧ Odd m ∧ p ≤ m ^ 2 ∧
      m ^ 2 ≤ C * q ^ 2 ∧ Odd ((lower q (m ^ 2)).natAbs.factorization p))
    (hmany : limit q C K < P.card) :
    ∃ m ∈ S, ¬IsSquare (truncatedLog (m ^ 2)).discr ∧
      Nonempty ((truncatedLog (m ^ 2)).Gal ≃* Equiv.Perm (Fin (m ^ 2))) := by
  obtain ⟨p,hp,hout⟩ : ∃ p ∈ P, ¬Occurs q C p := by
    by_contra! h
    exact hmany.not_ge (support hq hC hK P h)
  obtain ⟨hprime,m,hm,h3,ho,hpm,hn,hval⟩ := hP p hp
  have hd := discr_not_isSquare_of_odd_conductorProduct (pow_two m) ho
    (survives hprime hpm hn hout hval)
  exact ⟨m,hm,hd,(OddSquare.galois_iff h3).mpr hd⟩

/-- Pointwise consequence for a chosen odd prime power and a chosen root. -/
theorem symmetric {r a C K m : ℕ} (hr : r.Prime) (h2 : r ≠ 2) (ha : 0 < a)
    (hC : 0 < C) (hK : IntervalBound (r ^ a) K) (hm : 3 ≤ m) (ho : Odd m)
    (hn : m ^ 2 ≤ C * (r ^ a) ^ 2) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ p ≤ m ^ 2 ∧
      Odd ((lower (r ^ a) (m ^ 2)).natAbs.factorization p))
    (hmany : limit (r ^ a) C K < P.card) :
    ¬IsSquare (truncatedLog (m ^ 2)).discr ∧
      Nonempty ((truncatedLog (m ^ 2)).Gal ≃* Equiv.Perm (Fin (m ^ 2))) := by
  let : IsCyclic (ZMod ((r ^ a) ^ 2))ˣ := by
    rw [← pow_mul]
    exact ZMod.isCyclic_units_of_prime_pow r hr h2 _
  obtain ⟨k,hk,h⟩ := family (one_lt_pow₀ hr.one_lt ha.ne') hC hK {m} P
    (fun p hp => ⟨(hP p hp).1,m,mem_singleton_self m,hm,ho,(hP p hp).2.1,hn,
      (hP p hp).2.2⟩) hmany
  rwa [mem_singleton.mp hk] at h

end Yamamura.Research.UpperConductorSupport
