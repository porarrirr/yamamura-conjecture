module

public import Yamamura.Research.ClearedTruncatedLog
public import Yamamura.Research.HarmonicFibreDegree
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.NumberTheory.Multiplicity
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Yamamura.Research.SecondBandCoefficients
import Mathlib.Tactic.Linarith

/-! # Relative orders of prime divisors of the actual harmonic resultants

`core` through `actual_order_lt` are the local extraction from #986,
3a210c7a4fa6ecbfb98984cfcefbfcc0c409aafe. The row theorem of #1005 is
used below with a factor constructed from the two cyclotomic orders.
-/

@[expose] public section
namespace Yamamura.Research.ActualRelativeDegree

open Polynomial ClearedTruncatedLog

variable {p n d e j : ℕ} [Fact p.Prime]

/-- The factor left after removing the zero root from the short logarithm. -/
noncomputable def core (p j : ℕ) [Fact p.Prime] : (ZMod p)[X] :=
  ∑ i ∈ Finset.range j, C (((i + 1 : ℕ) : ZMod p)⁻¹) * X ^ i

theorem core_degree (hj : 0 < j) :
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
theorem leading_reduction (he : 0 < e) (hl : p ^ e ≤ n) (hu : n < p ^ (e + 1))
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
theorem core_factor (hd : 1 < d) (he : 0 < e)
    (hl : p ^ e ≤ n) (hu : n < p ^ (e + 1)) (hj : j = n / p ^ e)
    (hr : (p : ℤ) ∣ (cyclotomic d ℤ).resultant (integralPoly n (denominator n))) :
    ∃ Q : (ZMod p)[X], Irreducible Q ∧ Q ∣ cyclotomic d (ZMod p) ∧
      Q ∣ core p j := by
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
  refine ⟨Q, hQ, hF, ?_⟩
  obtain ⟨c, hc, hc'⟩ := leading_reduction he hl hu hj
  change B = _ at hc'
  rw [hc'] at hB
  rcases hQ.prime.dvd_mul.mp hB with h | h
  · exact (hQ.not_isUnit (isUnit_of_dvd_unit h (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)))).elim
  rcases hQ.prime.dvd_mul.mp (hQ.prime.dvd_of_dvd_pow h) with h | h
  · exact h
  have h0 := X_dvd_iff.mp ((hQ.dvd_symm irreducible_X h).trans hF)
  rw [show F = cyclotomic d (ZMod p) from rfl, cyclotomic_coeff_zero _ hd] at h0
  exact (one_ne_zero h0).elim

/-- Leading digit one excludes every conductor, even one divisible by p. -/
theorem no_first_digit (hd : 1 < d) (he : 0 < e)
    (hl : p ^ e ≤ n) (hu : n < p ^ (e + 1)) (hj : n / p ^ e = 1) :
    ¬ (p : ℤ) ∣ (cyclotomic d ℤ).resultant (integralPoly n (denominator n)) := by
  intro hr
  obtain ⟨Q, hQ, _, hf⟩ := core_factor hd he hl hu hj.symm hr
  have hc : core p 1 = 1 := by simp [core]
  rw [hc] at hf
  exact hQ.not_isUnit (isUnit_of_dvd_one hf)

theorem actual_factor (hd : 1 < d) (hpd : p.Coprime d) (he : 0 < e)
    (hl : p ^ e ≤ n) (hu : n < p ^ (e + 1)) (hj : j = n / p ^ e)
    (hr : (p : ℤ) ∣ (cyclotomic d ℤ).resultant (integralPoly n (denominator n))) :
    ∃ Q : (ZMod p)[X], Irreducible Q ∧ Q ∣ cyclotomic d (ZMod p) ∧
      Q ∣ core p j ∧ Q.natDegree = orderOf (ZMod.unitOfCoprime p hpd) := by
  obtain ⟨Q, hQ, hF, hf⟩ := core_factor hd he hl hu hj hr
  refine ⟨Q, hQ, hF, hf, ?_⟩
  simpa using natDegree_of_dvd_cyclotomic_of_irreducible (K := ZMod p) (p := p)
      (f := 1) (by simp) hpd hF hQ

theorem actual_order_lt (hd : 1 < d) (hpd : p.Coprime d) (he : 0 < e)
    (hl : p ^ e ≤ n) (hu : n < p ^ (e + 1))
    (hr : (p : ℤ) ∣ (cyclotomic d ℤ).resultant (integralPoly n (denominator n))) :
    orderOf (ZMod.unitOfCoprime p hpd) < n / p ^ e := by
  obtain ⟨Q, _, _, hQ, hdeg⟩ := actual_factor hd hpd he hl hu rfl hr
  have h := core_degree (p := p) (Nat.div_pos hl (Nat.pow_pos (Fact.out : p.Prime).pos))
  rw [← hdeg]
  exact (natDegree_le_of_dvd hQ h.1).trans_lt h.2

variable {r w D k : ℕ}

/-- The order test written as divisibility in the natural numbers. -/
theorem order_test (hc : p.Coprime d) (k : ℕ) :
    orderOf (ZMod.unitOfCoprime p hc) ∣ k ↔ d ∣ p^k - 1 := by
  have hp : p.Prime := Fact.out
  rw [orderOf_dvd_iff_pow_eq_one, ← Units.val_inj,
    Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one,
    ← Nat.cast_pow, ← Nat.cast_one (R := ZMod d), ZMod.natCast_eq_natCast_iff,
    Nat.ModEq.comm, Nat.modEq_iff_dvd' (Nat.one_le_pow k p hp.pos)]

/-- If every prime under an odd modulus divides x−1, lift all its
prime powers at once. The case k=0 is allowed. -/
theorem lift_iff {x : ℕ} (ho : Odd d) (hx : 1 ≤ x)
    (hs : ∀ l : ℕ, l.Prime → l ∣ d → l ∣ x-1) (k : ℕ) :
    d ∣ x^k - 1 ↔ d ∣ (x-1)*k := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd, Nat.dvd_iff_prime_pow_dvd_dvd ((x-1)*k)]
  refine forall_congr' fun l => forall_congr' fun i => forall_congr' fun hl =>
    forall_congr' fun hi => ?_
  by_cases hz : i = 0
  · simp [hz]
  have hld := (dvd_pow_self l hz).trans hi
  have hodd : Odd l := ho.of_dvd_nat hld
  have hs' := hs l hl hld
  have hne : ¬ l ∣ x := by
    intro h
    have h1 := (Nat.dvd_sub_iff_right hx h).mp hs'
    exact hl.ne_one (Nat.eq_one_of_dvd_one h1)
  have hval := Nat.emultiplicity_pow_sub_pow hl hodd hs' hne k
  rw [one_pow] at hval
  rw [pow_dvd_iff_le_emultiplicity, pow_dvd_iff_le_emultiplicity,
    hval, emultiplicity_mul hl.prime]

/-- For any divisor r retaining all primes of d, strip exactly the
relative order w from d. The order at the intermediate modulus D
is still the order modulo r. -/
theorem strip_order (ho : Odd d) (hpd : p.Coprime d) (hr : r ∣ d)
    (hs : ∀ l : ℕ, l.Prime → l ∣ d → l ∣ r) :
    ∃ w D : ℕ, 0 < w ∧ d = D*w ∧ r ∣ D ∧
      orderOf (ZMod.unitOfCoprime p hpd) =
        w * orderOf (ZMod.unitOfCoprime p (hpd.of_dvd_right hr)) ∧
      D ∣ p ^ orderOf (ZMod.unitOfCoprime p (hpd.of_dvd_right hr)) - 1 := by
  have hp : p.Prime := Fact.out
  have : NeZero d := ⟨ho.pos.ne'⟩
  have : NeZero r := ⟨(Nat.pos_of_dvd_of_pos hr ho.pos).ne'⟩
  have hpr := hpd.of_dvd_right hr
  let g := orderOf (ZMod.unitOfCoprime p hpr)
  let F := orderOf (ZMod.unitOfCoprime p hpd)
  have hg : 0 < g := orderOf_pos _
  have hF : 0 < F := orderOf_pos _
  have hret : r ∣ p^g - 1 := (order_test hpr g).mp (dvd_refl _)
  have lift (a : ℕ) : F ∣ g*a ↔ d ∣ (p^g-1)*a := by
    unfold F
    rw [order_test hpd, pow_mul]
    exact lift_iff ho (Nat.one_le_pow g p hp.pos)
      (fun l hl h => (hs l hl h).trans hret) a
  have hgf : g ∣ F := (order_test hpr F).mpr
    (hr.trans ((order_test hpd F).mp (dvd_refl _)))
  obtain ⟨w, hw⟩ := hgf
  have hw0 : 0 < w := Nat.pos_of_ne_zero (by intro he; simp [he] at hw; omega)
  obtain ⟨t, ht⟩ := hr
  have hwt : w ∣ t := by
    apply (Nat.mul_dvd_mul_iff_left hg).mp
    rw [← hw, lift]
    rw [ht]
    exact Nat.mul_dvd_mul_right hret t
  obtain ⟨a, ha⟩ := hwt
  have he : d = r*a*w := by rw [ht, ha, mul_comm w a, mul_assoc]
  refine ⟨w, r*a, hw0, he, dvd_mul_right _ _, hw.trans (Nat.mul_comm ..), ?_⟩
  have hdw := (lift w).mp hw.dvd
  rw [he] at hdw
  exact (Nat.mul_dvd_mul_iff_right hw0).mp hdw

/-- Given the degree equality, an arbitrary irreducible factor upstairs is
the expansion of the minimal polynomial of the corresponding root downstairs,
up to a unit. No splitting hypothesis on p is needed. -/
theorem descend_factor (hd : 1 < d) (hpd : p.Coprime d)
    (hD : 1 < D) (hpD : p.Coprime D) (hw : 0 < w) (he : d = D*w)
    {Q : (ZMod p)[X]} (hq : Irreducible Q) (hc : Q ∣ cyclotomic d (ZMod p))
    (hdeg : Q.natDegree = w * orderOf (ZMod.unitOfCoprime p hpD)) :
    ∃ M : (ZMod p)[X], M ≠ 0 ∧ M.Separable ∧ IsCoprime M X ∧
      M.natDegree = orderOf (ZMod.unitOfCoprime p hpD) ∧ expand (ZMod p) w M ∣ Q := by
  have hp : p.Prime := Fact.out
  have : Fact (Irreducible Q) := ⟨hq⟩
  have nz (a : ℕ) (ha : p.Coprime a) : NeZero (a : ZMod p) :=
    ⟨fun h => hp.coprime_iff_not_dvd.mp ha ((ZMod.natCast_eq_zero_iff _ _).mp h)⟩
  have := nz d hpd
  have := nz D hpD
  have : NeZero (d : AdjoinRoot Q) := by
    exact ⟨fun h => NeZero.ne (d : ZMod p) ((algebraMap (ZMod p) (AdjoinRoot Q)).injective
      (by rw [map_natCast, map_zero, h]))⟩
  have : NeZero (D : AdjoinRoot Q) := by
    exact ⟨fun h => NeZero.ne (D : ZMod p) ((algebraMap (ZMod p) (AdjoinRoot Q)).injective
      (by rw [map_natCast, map_zero, h]))⟩
  have hx : IsPrimitiveRoot (AdjoinRoot.root Q) d := by
    rw [← isRoot_cyclotomic_iff, IsRoot.def, ← map_cyclotomic d (algebraMap (ZMod p) (AdjoinRoot Q)),
      eval_map_algebraMap, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact hc
  let y := AdjoinRoot.root Q ^ w
  have hy : IsPrimitiveRoot y D := hx.pow (by omega) (he.trans (Nat.mul_comm ..))
  let M := minpoly (ZMod p) y
  have hi : Irreducible M :=
    minpoly.irreducible ((AdjoinRoot.isIntegral_root hq.ne_zero).pow w)
  have hm : M ∣ cyclotomic D (ZMod p) := by
    apply minpoly.dvd
    rw [← eval_map_algebraMap, map_cyclotomic, ← IsRoot.def, isRoot_cyclotomic_iff]
    exact hy
  have hmg : M.natDegree = orderOf (ZMod.unitOfCoprime p hpD) := by
    simpa using natDegree_of_dvd_cyclotomic_of_irreducible (K := ZMod p) (p := p)
      (f := 1) (by simp) hpD hm hi
  have hxM : IsCoprime M X := by
    apply IsCoprime.symm
    rw [irreducible_X.coprime_iff_not_dvd]
    intro h
    exact one_ne_zero ((cyclotomic_coeff_zero (ZMod p) hD).symm.trans (X_dvd_iff.mp (h.trans hm)))
  have hu : Q ∣ expand (ZMod p) w M := by
    rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq, ← eval_map_algebraMap,
      map_expand, expand_eval, eval_map_algebraMap]
    exact minpoly.aeval (ZMod p) y
  refine ⟨M, hi.ne_zero, (separable_cyclotomic D (ZMod p)).of_dvd hm, hxM, hmg, ?_⟩
  apply (associated_of_dvd_of_natDegree_le hu ((expand_ne_zero hw).mpr hi.ne_zero) ?_).dvd'
  rw [natDegree_expand, hmg, hdeg, Nat.mul_comm]

/-- A bound in terms of the leading digit. Multiplication by p^e
gives p^e Fw ≤ 2n. Any r retaining every prime of d works. -/
theorem actual_relative_degree (hd : 1 < d) (ho : Odd d) (hpd : p.Coprime d)
    (hr : r ∣ d) (hr1 : 1 < r) (hs : ∀ l : ℕ, l.Prime → l ∣ d → l ∣ r)
    (he : 0 < e) (hl : p ^ e ≤ n) (hu : n < p ^ (e + 1))
    (hres : (p : ℤ) ∣ (cyclotomic d ℤ).resultant (integralPoly n (denominator n))) :
    ∃ w D : ℕ, 0 < w ∧ d = D*w ∧ r ∣ D ∧
      D ∣ p ^ orderOf (ZMod.unitOfCoprime p (hpd.of_dvd_right hr)) - 1 ∧
      orderOf (ZMod.unitOfCoprime p hpd) =
        w * orderOf (ZMod.unitOfCoprime p (hpd.of_dvd_right hr)) ∧
      orderOf (ZMod.unitOfCoprime p hpd) * w ≤ 2*(n / p^e) := by
  have hp : p.Prime := Fact.out
  have : NeZero r := ⟨by omega⟩
  obtain ⟨w, D, hw, hed, hrD, hwg, hret⟩ := strip_order ho hpd hr hs
  have hD : 1 < D := hr1.trans_le (Nat.le_of_dvd
    (Nat.pos_of_dvd_of_pos (show D ∣ d from ⟨w, hed⟩) ho.pos) hrD)
  have hpD := hpd.of_dvd_right (show D ∣ d from ⟨w, hed⟩)
  have hg : orderOf (ZMod.unitOfCoprime p hpD) =
      orderOf (ZMod.unitOfCoprime p (hpd.of_dvd_right hr)) := by
    refine Nat.dvd_antisymm ((order_test hpD _).mpr hret) ?_
    exact (order_test _ _).mpr (hrD.trans ((order_test hpD _).mp (dvd_refl _)))
  let b := n / p^e
  obtain ⟨Q, hq, hc, hf, hdeg⟩ := actual_factor hd hpd he hl hu rfl hres
  obtain ⟨M, hM, hsep, hx, hmg, hdv⟩ := descend_factor hd hpd hD hpD hw hed hq hc
    (hdeg.trans (by rw [hg, hwg]))
  have hF : orderOf (ZMod.unitOfCoprime p hpd) = w * M.natDegree := by rw [hmg, hg, hwg]
  refine ⟨w, D, hw, hed, hrD, hret, hwg, ?_⟩
  have ht : 0 < p ^ e := Nat.pow_pos hp.pos
  have hb : b < p := by
    unfold b
    rw [Nat.div_lt_iff_lt_mul ht, mul_comm]
    rwa [pow_succ] at hu
  have hwb : w ≤ b := by
    have := actual_order_lt hd hpd he hl hu hres
    rw [hwg] at this
    exact (Nat.le_mul_of_pos_right w (orderOf_pos _)).trans this.le
  rw [hF, ← one_mul (w * M.natDegree)]
  apply HarmonicFibreDegree.harmonic_degree (P := core p b * X)
    hw hwb (one_mul b).le _ hM hsep hx (dvd_mul_of_dvd_left (hdv.trans hf) _)
  · simp
  · intro l hl'
    cases l with
    | zero => omega
    | succ i =>
      rw [coeff_mul_X, core, finsetSum_coeff]
      simp
  · intro k hk hk'
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun h => (hk'.trans_lt hb).not_ge (Nat.le_of_dvd hk h)

end Yamamura.Research.ActualRelativeDegree
