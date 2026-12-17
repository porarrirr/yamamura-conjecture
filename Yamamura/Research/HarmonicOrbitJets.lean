module

public import Yamamura.Research.ClearedTruncatedLog
public import Mathlib.Data.Nat.Dist
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Yamamura.Research.SecondBandCoefficients
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Local factors of actual conductors and short harmonic polynomials -/

@[expose] public section
namespace Yamamura.Research.HarmonicOrbitJets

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
theorem actual_factor (hd : 1 < d) (hpd : p.Coprime d) (he : 0 < e)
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

theorem actual_order_lt (hd : 1 < d) (hpd : p.Coprime d) (he : 0 < e)
    (hl : p ^ e ≤ n) (hu : n < p ^ (e + 1))
    (hr : (p : ℤ) ∣ (cyclotomic d ℤ).resultant (integralPoly n (denominator n))) :
    orderOf (ZMod.unitOfCoprime p hpd) < n / p ^ e := by
  obtain ⟨Q, _, _, hQ, hdeg⟩ := actual_factor hd hpd he hl hu rfl hr
  have h := core_degree (p := p) (Nat.div_pos hl (Nat.pow_pos (Fact.out : p.Prime).pos))
  rw [← hdeg]
  exact (natDegree_le_of_dvd hQ h.1).trans_lt h.2


noncomputable def harmonic (p j : ℕ) [Fact p.Prime] : (ZMod p)[X] := core p j * X

theorem harmonic_deriv (hj : j < p) :
    (1-X) * derivative (harmonic p j) = 1 - X ^ j := by
  have h : derivative (harmonic p j) = ∑ i ∈ Finset.range j, X ^ i := by
    rw [harmonic, core, Finset.sum_mul, derivative_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have h0 : ((i+1 : ℕ) : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      exact fun hd => (by have := Nat.le_of_dvd (Nat.succ_pos i) hd; omega)
    rw [mul_assoc, ← pow_succ, derivative_C_mul_X_pow, inv_mul_cancel₀ h0, C_1, one_mul,
      Nat.add_sub_cancel]
  rw [h, ← neg_sub X 1, neg_mul, mul_geom_sum, neg_sub]

variable {A B L E D : ℕ}

private noncomputable def wt (P : (ZMod p)[X]) :=
  if P = 0 then 0 else P.natDegree + 1

private theorem lower_weight (P : (ZMod p)[X]) (w : ZMod p) :
    wt (derivative P + C w * P) ≤ wt P := by
  by_cases hz : P = 0
  · simp [hz]
  unfold wt
  split
  · exact Nat.zero_le _
  exact Nat.add_le_add_right ((natDegree_add_le _ _).trans
    (max_le ((natDegree_derivative_le _).trans (Nat.sub_le _ _))
      (natDegree_C_mul_le _ _))) _

private theorem strict_weight {P : (ZMod p)[X]} (h : P ≠ 0) :
    wt (derivative P) < wt P := by
  unfold wt
  rw [ite_eq_right h]
  split
  · omega
  next h' =>
    have hpos : P.natDegree ≠ 0 := by
      rintro he
      obtain ⟨b, hb⟩ := natDegree_eq_zero.mp he
      exact h' (hb ▸ derivative_C)
    exact Nat.add_lt_add_right (natDegree_derivative_lt hpos) _

private theorem lowered_zero {P : (ZMod p)[X]} {w : ZMod p}
    (hw : w ≠ 0) (h : derivative P + C w * P = 0) : P = 0 := by
  by_contra hP
  have he := eq_neg_of_add_eq_zero_left h
  have hd : wt (derivative P) = wt P := by
    rw [he]
    simp [wt, mul_ne_zero (C_ne_zero.mpr hw) hP, hP, natDegree_C_mul hw]
  exact (strict_weight hP).ne hd

/-- A confluent Vandermonde argument in the local coordinate X. Each step
removes one coefficient, and loses exactly one order of precision. -/
private theorem block_zero (hj : j < p) (hA : A ≤ p)
    (N : ℕ) (hn : N ≤ j) (P : Fin A → (ZMod p)[X])
    (hw : ∑ i, wt (P i) ≤ N)
    (hz : X ^ N ∣ ∑ i : Fin A, (1-X) ^ (i : ℕ) * (P i).comp (harmonic p j)) :
    ∀ i, P i = 0 := by
  induction N generalizing P with
  | zero =>
    intro i
    have h := (Finset.single_le_sum (f := fun k => wt (P k))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hw
    by_contra hi
    simp [wt, hi] at h
  | succ N ih =>
    intro a
    by_contra ha
    let H := harmonic p j
    let Q : Fin A → (ZMod p)[X] :=
      fun i => derivative (P i) + C ((a.val : ZMod p) - i.val) * P i
    have hw' : ∑ i, wt (Q i) ≤ N := by
      have hlt : ∑ i, wt (Q i) < ∑ i, wt (P i) := by
        refine Finset.sum_lt_sum (fun i _ => lower_weight _ _) ⟨a, Finset.mem_univ _, ?_⟩
        simpa [Q] using strict_weight ha
      omega
    have hz' : X ^ N ∣ ∑ i : Fin A, (1-X) ^ i.val * (Q i).comp H := by
      let V : Fin A → (ZMod p)[X] := fun i => (1-X) ^ i.val * (P i).comp H
      have hv : X ^ N ∣ (1-X) * derivative (∑ i, V i) +
          C (a.val : ZMod p) * (∑ i, V i) := by
        apply dvd_add
        · exact dvd_mul_of_dvd_right (pow_sub_one_dvd_derivative_of_pow_dvd hz) _
        · exact dvd_mul_of_dvd_right ((pow_dvd_pow X (Nat.le_succ N)).trans hz) _
      rw [← dvd_sub_left hv, derivative_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro i _
      have hh : (1-X) * derivative H = 1-X^j := harmonic_deriv hj
      have hpow : (1-X : (ZMod p)[X]) * derivative ((1-X) ^ i.val) =
          -C (i.val : ZMod p) * (1-X)^i.val := by
        cases i.val with
        | zero => simp
        | succ k =>
          rw [derivative_pow_succ, derivative_sub, derivative_one, derivative_X,
            Nat.cast_succ, pow_succ]
          ring
      refine (pow_dvd_pow X (show N ≤ j by omega)).trans ?_
      refine ⟨(1-X)^i.val * (derivative (P i)).comp H, ?_⟩
      dsimp only [Q, V]
      rw [add_comp, mul_comp, C_comp, map_sub, derivative_mul, derivative_comp]
      linear_combination -((P i).comp H) * hpow - ((1-X)^i.val *
        (derivative (P i)).comp H) * hh
    have hQ := ih (by omega) Q hw' hz'
    have he : ∀ i, i ≠ a → P i = 0 := by
      intro i hi
      apply lowered_zero _ (hQ i)
      rw [sub_ne_zero, ne_eq, ZMod.natCast_eq_natCast_iff, Nat.ModEq,
        Nat.mod_eq_of_lt (a.isLt.trans_le hA), Nat.mod_eq_of_lt (i.isLt.trans_le hA)]
      exact fun eq => hi (Fin.ext eq.symm)
    rw [Finset.sum_eq_single a (by
      intro i _ hi
      rw [he i hi, zero_comp, mul_zero]) (by simp)] at hz
    have hv := (hQ a)
    simp only [Q, sub_self, C_0, zero_mul, add_zero] at hv
    have hdeg : (P a).natDegree ≤ N := by
      have h := (Finset.single_le_sum (f := fun k => wt (P k))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans hw
      simp [wt, ha] at h
      exact h
    have hc : (P a).coeff 0 = 0 := by
      have hh := (X_pow_dvd_iff.mp hz 0 (by omega))
      simpa [coeff_zero_eq_eval_zero, eval_comp, harmonic] using hh
    apply ha
    ext k
    cases k with
    | zero => simpa using hc
    | succ k =>
      by_cases hk : k+1 ≤ N
      · have h0 : ((k : ZMod p) + 1) ≠ 0 := by
          rw [← Nat.cast_succ, ne_eq, ZMod.natCast_eq_zero_iff]
          exact fun hd => (by have := Nat.le_of_dvd (Nat.succ_pos k) hd; omega)
        have hx := congrArg (fun R : (ZMod p)[X] => R.coeff k) hv
        simp only [coeff_derivative, coeff_zero] at hx
        rw [coeff_zero, (mul_eq_zero.mp hx).resolve_right h0]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_zero]


/-- Exponents used to index the blocks in the auxiliary polynomial. -/
def shift (j d : ℕ) (r : Fin B × Fin E) : ℕ := r.1.val * j + r.2.val * d

def Separated (j d B E N : ℕ) : Prop :=
  ∀ r s : Fin B × Fin E, r ≠ s → shift j d r ≤ shift j d s →
    shift j d r + N ≤ shift j d s

private abbrev Weights (p A B L E : ℕ) := (Fin B × Fin E) → Fin A → Fin L → ZMod p

private noncomputable def entry (w : Fin L → ZMod p) : (ZMod p)[X] :=
  ∑ k : Fin L, C (w k) * X ^ k.val

private theorem entry_wt (w : Fin L → ZMod p) : wt (entry w) ≤ L := by
  have he : (entry w).natDegree ≤ L-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_X_pow]
    omega
  unfold wt
  split
  · exact Nat.zero_le _
  next h =>
    have hl : L ≠ 0 := by rintro rfl; simp [entry] at h
    omega

private theorem entry_coeff (w : Fin L → ZMod p) (i : Fin L) :
    (entry w).coeff i.val = w i := by
  rw [entry, finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    rw [coeff_C_mul_X_pow, ite_eq_right (fun h => hk (Fin.ext h.symm))]
  · simp

private noncomputable def term (p j t a c : ℕ) [Fact p.Prime] : (ZMod p)[X] :=
  X^t * ((1-X)^a * harmonic p j ^ c)

private noncomputable def auxiliary (j d : ℕ) (w : Weights p A B L E) : (ZMod p)[X] :=
  ∑ r, ∑ i : Fin A, ∑ k : Fin L,
    C (w r i k) * term p j (shift j d r) i.val k.val

private theorem auxiliary_inj (hj : j < p) (hA : A ≤ p) (hN : A*L ≤ j)
    (hs : Separated j d B E (A*L)) (w : Weights p A B L E)
    (hz : auxiliary j d w = 0) : w = 0 := by
  classical
  let F := fun r => ∑ i : Fin A, (1-X)^i.val * (entry (w r i)).comp (harmonic p j)
  have hsum : ∑ r, X ^ (shift j d r) * F r = 0 := by
    rw [← hz, auxiliary]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [F, entry]
    simp only [sum_comp, mul_comp, C_comp, pow_comp, X_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    unfold term
    ring
  by_contra hne
  let S := Finset.univ.filter fun r => w r ≠ 0
  have hS : S.Nonempty := by
    by_contra hn
    exact hne (funext fun r => by
      by_contra h
      exact hn ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
  obtain ⟨r, hr, hmin⟩ := Finset.exists_min_image S (shift j d) hS
  have hrest : X ^ (shift j d r + A*L) ∣
      ∑ s ∈ Finset.univ.erase r, X ^ shift j d s * F s := by
    apply Finset.dvd_sum
    intro s h
    by_cases hn : w s = 0
    · simp [F, entry, hn]
    have hm := hmin s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
    exact dvd_mul_of_dvd_left
      (pow_dvd_pow _ (hs r s (Finset.mem_erase.mp h).1.symm hm)) _
  have hpart : X ^ (shift j d r + A*L) ∣ X ^ shift j d r * F r := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)] at hsum
    rw [eq_neg_of_add_eq_zero_left hsum]
    exact dvd_neg.mpr hrest
  rw [pow_add, mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at hpart
  have hwt : ∑ i, wt (entry (w r i)) ≤ A*L :=
    (Finset.sum_le_sum fun i _ => entry_wt (w r i)).trans (by simp)
  have he := block_zero hj hA _ hN _ hwt hpart
  apply (Finset.mem_filter.mp hr).2
  funext i k
  rw [← entry_coeff (w r i), he i, coeff_zero]
  rfl

private theorem auxiliary_degree (hj : 0 < j) (w : Weights p A B L E) :
    (auxiliary j d w).natDegree ≤ A + (B+L)*j + E*d := by
  have hh : (harmonic p j).natDegree ≤ j := by
    apply natDegree_mul_le.trans
    rw [natDegree_X]
    exact (core_degree hj).2
  have hu : (1-X : (ZMod p)[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by simp)
  apply natDegree_sum_le_of_forall_le
  intro r _
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_sum_le_of_forall_le
  intro k _
  apply (natDegree_C_mul_le _ _).trans
  unfold term
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow, shift, add_mul]
  have h1 := Nat.mul_le_mul_right j r.1.isLt.le
  have h2 := Nat.mul_le_mul_right d r.2.isLt.le
  have h3 := (natDegree_pow_le (p := harmonic p j) (n := k.val)).trans
    (Nat.mul_le_mul k.isLt.le hh)
  have h4 := (natDegree_pow_le (p := (1-X : (ZMod p)[X])) (n := i.val)).trans
    (Nat.mul_le_mul i.isLt.le hu)
  have h5 := natDegree_mul_le (p := (1-X : (ZMod p)[X])^i.val) (q := harmonic p j^k.val)
  omega


/-- Euler derivative with the denominator of the short logarithm removed. -/
noncomputable def theta (p : ℕ) [Fact p.Prime] : Module.End (ZMod p) (ZMod p)[X] where
  toFun P := X * (1-X) * derivative P
  map_add' _ _ := by rw [derivative_add, mul_add]
  map_smul' z P := by rw [derivative_smul, RingHom.id_apply, mul_smul_comm]

private theorem theta_term (hj : j < p) (t a c : ℕ) :
    theta p (term p j t a c) =
    ((t : ZMod p) + a) • term p j t (a+1) c - (a : ZMod p) • term p j t a c +
    (c : ZMod p) • (term p j t a (c-1) - term p j t (a+1) (c-1) -
      (term p j (t+j) a (c-1) - term p j (t+j) (a+1) (c-1))) := by
  have ht : (X : (ZMod p)[X]) * derivative (X^t) = C (t : ZMod p) * X^t := by
    cases t with
    | zero => simp
    | succ k => rw [derivative_X_pow_succ, pow_succ, Nat.cast_succ]; ring
  have ha : (1-X : (ZMod p)[X]) * derivative ((1-X) ^ a) =
      -C (a : ZMod p) * (1-X)^a := by
    cases a with
    | zero => simp
    | succ k =>
      rw [derivative_pow_succ, derivative_sub, derivative_one, derivative_X,
        Nat.cast_succ, pow_succ]
      ring
  change (X : (ZMod p)[X]) * (1-X) * derivative (term p j t a c) = _
  simp only [term, derivative_mul, derivative_pow (harmonic p j), smul_eq_C_mul, map_add,
    pow_succ (1-X : (ZMod p)[X]), pow_add X t j]
  linear_combination ((1-X : (ZMod p)[X]) * ((1-X : (ZMod p)[X])^a * harmonic p j ^ c)) * ht +
    (X * X^t * harmonic p j ^ c) * ha +
    (X * X^t * (1-X : (ZMod p)[X])^a * C (c : ZMod p) * harmonic p j ^ (c-1)) * harmonic_deriv hj

/-- A representative modulo Q supported on W by V possible exponents.
Using a rectangle of exponents does not require distinctness in the rectangle. -/
private def Short (Q : (ZMod p)[X]) (j W V : ℕ) (T : (ZMod p)[X]) : Prop :=
  ∃ R, Q ∣ T - R ∧ ∀ k : ℕ,
    (∀ a : Fin W, ∀ b : Fin V, k ≠ a.val + b.val * j) → R.coeff k = 0

variable {Q T U : (ZMod p)[X]} {W V : ℕ}

private theorem Short.add (h : Short Q j W V T) (h' : Short Q j W V U) :
    Short Q j W V (T+U) := by
  obtain ⟨R, hR, h1⟩ := h
  obtain ⟨S, hS, h2⟩ := h'
  exact ⟨R+S, by rw [add_sub_add_comm]; exact dvd_add hR hS,
    fun k hk => by rw [coeff_add, h1 k hk, h2 k hk, add_zero]⟩

private theorem Short.sub (h : Short Q j W V T) (h' : Short Q j W V U) :
    Short Q j W V (T-U) := by
  obtain ⟨R, hR, h1⟩ := h
  obtain ⟨S, hS, h2⟩ := h'
  exact ⟨R-S, by rw [sub_sub_sub_comm]; exact dvd_sub hR hS,
    fun k hk => by rw [coeff_sub, h1 k hk, h2 k hk, sub_zero]⟩

private theorem Short.scale (z : ZMod p) (h : Short Q j W V T) :
    Short Q j W V (z • T) := by
  obtain ⟨R, hR, h1⟩ := h
  exact ⟨z • R, by rw [← smul_sub, smul_eq_C_mul]; exact dvd_mul_of_dvd_right hR _,
    fun k hk => by rw [smul_eq_C_mul, coeff_C_mul, h1 k hk, mul_zero]⟩

private theorem Short.sum {ι : Type} (s : Finset ι) {F : ι → (ZMod p)[X]}
    (h : ∀ i, Short Q j W V (F i)) : Short Q j W V (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a).add ih

/-- At each differentiation the first exponent can grow by one.
The second can only grow upon consuming a logarithm. -/
private theorem term_short (hj : j < p) (hx : Q ∣ X ^ d - 1) (hh : Q ∣ harmonic p j)
    (r a b c u : ℕ) (ha : a+r < W) (hb : b+c < V) :
    Short Q j W V ((theta p ^ r) (term p j (b*j+u*d) a c)) := by
  induction r generalizing a b c with
  | zero =>
    rw [pow_zero, one_apply_eq_self, term]
    by_cases hc : c = 0
    · subst c
      rw [pow_zero, mul_one, pow_add, mul_comm u d, pow_mul]
      refine ⟨X^(b*j) * (1-X)^a, ?_, ?_⟩
      · have h := hx.trans (sub_dvd_pow_sub_pow (X^d) 1 u)
        rw [one_pow] at h
        convert dvd_mul_of_dvd_left h (X^(b*j) * (1-X)^a) using 1
        ring
      intro k hk
      rw [coeff_X_pow_mul']
      split
      next h =>
        have ha' : a < k - b*j := by
          by_contra! hle
          exact hk ⟨k-b*j, by omega⟩ ⟨b, by omega⟩ (Nat.sub_add_cancel h).symm
        apply coeff_eq_zero_of_natDegree_lt
        have hu : (1-X : (ZMod p)[X]).natDegree ≤ 1 :=
          (natDegree_sub_le _ _).trans (by simp)
        exact (natDegree_pow_le.trans (Nat.mul_le_mul_left a hu)).trans_lt
          (by simpa using ha')
      · rfl
    · exact ⟨0, by rw [sub_zero]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
        (hh.trans (dvd_pow_self _ hc)) _) _, by simp⟩
  | succ r ih =>
    rw [pow_succ, mul_apply_eq_comp, theta_term hj, map_add, map_sub, map_smul,
      map_smul, map_smul, map_sub, map_sub, map_sub]
    refine Short.add (Short.sub (Short.scale _ (ih (a+1) b c (by omega) hb))
      (Short.scale _ (ih a b c (by omega) hb))) ?_
    by_cases hc : c = 0
    · subst c
      rw [Nat.cast_zero, zero_smul]
      exact ⟨0, by simp, by simp⟩
    rw [show b*j+u*d+j = (b+1)*j+u*d by ring]
    exact Short.scale _ (Short.sub
      (Short.sub (ih a b _ (by omega) (by omega)) (ih (a+1) b _ (by omega) (by omega)))
      (Short.sub (ih a (b+1) _ (by omega) (by omega))
        (ih (a+1) (b+1) _ (by omega) (by omega))))


private theorem auxiliary_short (hj : j < p) (hx : Q ∣ X ^ d - 1)
    (hh : Q ∣ harmonic p j) (w : Weights p A B L E) (r : Fin D) :
    Short Q j (A+D) (B+L) ((theta p ^ r.val) (auxiliary j d w)) := by
  simp only [auxiliary, map_sum, C_mul', map_smul]
  refine Short.sum _ fun s => Short.sum _ fun i => Short.sum _ fun k => ?_
  exact Short.scale _ (term_short hj hx hh r.val i.val s.1.val k.val s.2.val (by omega)
    (by omega))

private theorem annihilate (hj : j < p) (hx : Q ∣ X ^ d - 1)
    (hh : Q ∣ harmonic p j) (hcount : D*(A+D)*(B+L) < A*B*L*E) :
    ∃ w : Weights p A B L E, w ≠ 0 ∧
      ∀ r : Fin D, Q ∣ (theta p ^ r.val) (auxiliary j d w) := by
  classical
  have h := fun (w : Weights p A B L E) (r : Fin D) =>
    auxiliary_short hj hx hh w r
  unfold Short at h
  choose R hR hS using h
  let jets (w : Weights p A B L E) (r : Fin D) (a : Fin (A+D)) (b : Fin (B+L)) :=
    (R w r).coeff (a.val+b.val*j)
  obtain ⟨w, v, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt jets (by
    simp only [Weights, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card, ← pow_mul]
    apply Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt
    convert hcount using 1 <;> ring)
  refine ⟨w-v, sub_ne_zero.mpr hne, fun r => ?_⟩
  have he : R w r = R v r := by
    ext k
    by_cases hk : ∀ a : Fin (A+D), ∀ b : Fin (B+L), k ≠ a.val+b.val*j
    · rw [hS w r k hk, hS v r k hk]
    push Not at hk
    obtain ⟨a, b, rfl⟩ := hk
    exact congrFun (congrFun (congrFun heq r) a) b
  have hsub : auxiliary j d (w-v) = auxiliary j d w - auxiliary j d v := by
    simp only [auxiliary, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
  rw [hsub, map_sub]
  have hv := dvd_sub (hR w r) (hR v r)
  rwa [he, sub_sub_sub_cancel_right] at hv

private theorem step_power (hQ : Irreducible Q) (hx : ¬ Q ∣ X * (1-X))
    {r : ℕ} (hr : r+1 < p) (ht : Q^(r+1) ∣ T) (ht' : Q^(r+1) ∣ theta p T) :
    Q^(r+2) ∣ T := by
  obtain ⟨U, rfl⟩ := ht
  change Q^(r+1) ∣ X * (1-X) * derivative (Q^(r+1)*U) at ht'
  rw [derivative_mul, mul_add, dvd_add_left
    (dvd_mul_of_dvd_right (dvd_mul_right _ _) _), derivative_pow_succ] at ht'
  have hdiv : Q ∣ X * (1-X) * (C ((r : ZMod p)+1) * derivative Q * U) := by
    rw [← mul_dvd_mul_iff_left (pow_ne_zero r hQ.ne_zero)]
    rw [pow_succ] at ht'
    convert ht' using 1
    ring
  have h₁ := (hQ.prime.dvd_mul.mp hdiv).resolve_left hx
  have h₂ : ¬ Q ∣ C ((r : ZMod p)+1) := by
    have h0 : ((r : ZMod p)+1) ≠ 0 := by
      rw [← Nat.cast_succ, ne_eq, ZMod.natCast_eq_zero_iff]
      exact fun hd => (Nat.not_le_of_gt hr) (Nat.le_of_dvd (Nat.succ_pos r) hd)
    exact fun h => hQ.not_isUnit (isUnit_of_dvd_unit h (isUnit_C.mpr
      (isUnit_iff_ne_zero.mpr h0)))
  have h₃ : ¬ Q ∣ derivative Q := fun h => hQ.not_isUnit
    (((separable_def Q).mp (PerfectField.separable_of_irreducible hQ)).isUnit_of_dvd h)
  have hU := (hQ.prime.dvd_mul.mp h₁).resolve_left
    (fun h => (hQ.prime.dvd_mul.mp h).elim h₂ h₃)
  rw [pow_succ _ (r+1)]
  exact mul_dvd_mul_left _ hU

private theorem jets_power (hQ : Irreducible Q) (hx : ¬ Q ∣ X * (1-X))
    (hD : D ≤ p) (h : ∀ r : Fin D, Q ∣ (theta p ^ r.val) T) :
    Q ^ D ∣ T := by
  induction D generalizing T with
  | zero => simp
  | succ D ih =>
    have hz : Q ∣ T := by simpa using h ⟨0, Nat.succ_pos _⟩
    have ht := ih (T := T) (by omega) (fun r => h r.castSucc)
    have ht' := ih (T := theta p T) (by omega) (fun r => by
      simpa only [Fin.val_succ, pow_succ, mul_apply_eq_comp] using h r.succ)
    cases D with
    | zero => simpa using hz
    | succ r => exact step_power hQ hx (by omega) ht ht'

/-- Finite order bound for a prime divisor of the actual integral
resultant. No auxiliary polynomial or nonvanishing hypothesis is needed. -/
theorem separated_order (hd : 1 < d) (hpd : p.Coprime d) (he : 0 < e)
    (hl : p ^ e ≤ n) (hu : n < p ^ (e + 1)) (hj : j = n / p ^ e)
    (hr : (p : ℤ) ∣ (cyclotomic d ℤ).resultant (integralPoly n (denominator n)))
    (hA : A ≤ p) (hN : A*L ≤ j) (hD : D ≤ p)
    (hcount : D*(A+D)*(B+L) < A*B*L*E) (hs : Separated j d B E (A*L)) :
    D * orderOf (ZMod.unitOfCoprime p hpd) ≤ A + (B+L)*j + E*d := by
  obtain ⟨Q, hQ, hF, hc, hdeg⟩ := actual_factor hd hpd he hl hu hj hr
  have hp : p.Prime := Fact.out
  have ht : 0 < p^e := Nat.pow_pos hp.pos
  have hj0 : 0 < j := hj.symm ▸ Nat.div_pos hl ht
  have hj' : j < p := by
    rw [hj, Nat.div_lt_iff_lt_mul ht, mul_comm]
    rwa [pow_succ] at hu
  have : NeZero (d : ZMod p) := ⟨fun h =>
    hp.coprime_iff_not_dvd.mp hpd ((ZMod.natCast_eq_zero_iff _ _).mp h)⟩
  have hx : ¬ Q ∣ X * (1-X) := by
    intro h
    rcases hQ.prime.dvd_mul.mp h with h | h
    · have h0 := X_dvd_iff.mp ((hQ.dvd_symm irreducible_X h).trans hF)
      rw [cyclotomic_coeff_zero _ hd] at h0
      exact one_ne_zero h0
    · have h1 : Q ∣ X - C 1 := by rw [C_1, ← neg_sub, dvd_neg]; exact h
      exact (isRoot_cyclotomic_iff.mp (dvd_iff_isRoot.mp
        ((hQ.dvd_symm (irreducible_X_sub_C 1) h1).trans hF))).ne_one hd rfl
  obtain ⟨w, hw, hz⟩ := annihilate hj' (hF.trans (cyclotomic.dvd_X_pow_sub_one _ _))
    (dvd_mul_of_dvd_left hc X) hcount
  have hn : auxiliary j d w ≠ 0 := fun h => hw (auxiliary_inj hj' hA hN hs w h)
  have hm := natDegree_le_of_dvd (jets_power hQ hx hD hz) hn
  rw [natDegree_pow, hdeg] at hm
  exact hm.trans (auxiliary_degree hj0 w)


/-- Distinct exponent blocks closer than N produce a short relation
between d and j. The multiplier of d is necessarily positive. -/
private theorem close_pair {N : ℕ} (hN : N ≤ j) (hs : ¬ Separated j d B E N) :
    ∃ u v : ℕ, 0 < u ∧ u < E ∧ v < B ∧ Nat.dist (u*d) (v*j) < N := by
  unfold Separated at hs
  push Not at hs
  obtain ⟨a, b, hab, he, hg⟩ := hs
  unfold shift at he hg
  have aux (r s : Fin B × Fin E) (hrs : r ≠ s)
      (h1 : shift j d r < shift j d s + N) (h2 : shift j d s < shift j d r + N)
      (h3 : r.2.val ≤ s.2.val) :
      ∃ u v : ℕ, 0 < u ∧ u < E ∧ v < B ∧ Nat.dist (u*d) (v*j) < N := by
    unfold shift at h1 h2
    have h4 : s.1.val ≤ r.1.val := by
      by_contra! h
      have hj := Nat.mul_le_mul_right j (show r.1.val+1 ≤ s.1.val from h)
      rw [add_mul, one_mul] at hj
      have := Nat.mul_le_mul_right d h3
      omega
    have h5 : r.2.val < s.2.val := by
      by_contra! h
      have eq : r.2.val = s.2.val := by omega
      have hne : s.1.val < r.1.val := by
        exact lt_of_le_of_ne h4 (fun h => hrs (Prod.ext (Fin.ext h.symm) (Fin.ext eq)))
      have hj := Nat.mul_le_mul_right j (show s.1.val+1 ≤ r.1.val from hne)
      rw [add_mul, one_mul] at hj
      rw [eq] at h1
      omega
    refine ⟨s.2.val-r.2.val, r.1.val-s.1.val, by omega, by omega, by omega, ?_⟩
    rw [Nat.sub_mul, Nat.sub_mul, Nat.dist]
    have := Nat.mul_le_mul_right j h4
    have := Nat.mul_le_mul_right d h3
    omega
  have hh : shift j d a < shift j d b + N := by unfold shift; omega
  rcases le_total a.2.val b.2.val with h | h
  · exact aux a b hab hh hg h
  exact aux b a hab.symm hg hh h

/-- If a lower bound F on the order is large, a bounded multiple of d
must lie close to a multiple of the leading digit. -/
theorem actual_gap {M U F : ℕ}
    (hd : 1 < d) (hpd : p.Coprime d) (he : 0 < e) (hl : p ^ e ≤ n)
    (hu : n < p ^ (e + 1)) (hj : j = n / p ^ e)
    (hr : (p : ℤ) ∣ (cyclotomic d ℤ).resultant (integralPoly n (denominator n)))
    (hf : 8 ≤ F) (ho : F ≤ orderOf (ZMod.unitOfCoprime p hpd))
    (hm : d ≤ M*F) (ht : j ≤ U*F) (hsize : 896*M^2*U ≤ j) :
    ∃ u v : ℕ, 0 < u ∧ u < 16*U ∧ v < 16*M ∧ Nat.dist (u*d) (v*j) < 896*M^2*U := by
  have hjp : j < p := by
    rw [hj, Nat.div_lt_iff_lt_mul (Nat.pow_pos (Fact.out : p.Prime).pos), mul_comm]
    rwa [pow_succ] at hu
  have hj' := actual_order_lt hd hpd he hl hu hr
  rw [← hj] at hj'
  have hm0 : 0 < M := by by_contra! h; rw [Nat.eq_zero_of_le_zero h, zero_mul] at hm; omega
  have hu0 : 0 < U := by by_contra! h; rw [Nat.eq_zero_of_le_zero h, zero_mul] at ht; omega
  let D := 56*M*U
  have hN : D*(16*M) = 896*M^2*U := by unfold D; ring
  have hD : D ≤ p := by
    have := Nat.le_mul_of_pos_right D (show 0 < 16*M by omega)
    omega
  have hc : D*(D+D)*(16*M+16*M) < D*(16*M)*(16*M)*(16*U) := by
    unfold D
    linarith only [show 0 < M^3*U^2 by positivity]
  apply close_pair (B := 16*M) (E := 16*U) hsize
  intro hs
  rw [← hN] at hs hsize
  have hbound := (Nat.mul_le_mul_left D ho).trans
    (separated_order hd hpd he hl hu hj hr hD hsize hD hc hs)
  unfold D at hbound
  have h1 := Nat.mul_le_mul_left (32*M) ht
  have h2 := Nat.mul_le_mul_left (16*U) hm
  have h3 := Nat.mul_le_mul_left (8*M*U) hf
  have hp : 0 < M*U := by positivity
  nlinarith only [hbound, h1, h2, h3, hp]

/-- The integral approximation in the gap lemma restricts the actual prime
power. When n / d is a multiple of q this is a short residue modulo q. -/
theorem actual_residue {M U F s : ℕ}
    (hd : 1 < d) (hpd : p.Coprime d) (he : 0 < e) (hl : p ^ e ≤ n)
    (hu : n < p ^ (e + 1)) (hj : j = n / p ^ e) (hs : n = s*d)
    (hr : (p : ℤ) ∣ (cyclotomic d ℤ).resultant (integralPoly n (denominator n)))
    (hf : 8 ≤ F) (ho : F ≤ orderOf (ZMod.unitOfCoprime p hpd))
    (hm : d ≤ M*F) (ht : j ≤ U*F) (hsize : 896*M^2*U ≤ j) :
    ∃ u v : ℕ, 0 < u ∧ u < 16*U ∧ v < 16*M ∧
      Nat.dist (u*p^e) (v*s) * d < (896*M^2*U + 16*M)*p^e := by
  obtain ⟨u, v, hu', hu0, hv, hgap⟩ := actual_gap hd hpd he hl hu hj hr hf ho hm ht hsize
  have ht' : 0 < p^e := Nat.pow_pos (Fact.out : p.Prime).pos
  have hdist : Nat.dist (j*p^e) n < p^e := by
    rw [hj, Nat.dist_eq_sub_of_le (Nat.div_mul_le_self _ _), ← Nat.mod_eq_sub_div_mul]
    exact Nat.mod_lt _ ht'
  refine ⟨u, v, hu', hu0, hv, ?_⟩
  rw [← Nat.dist_mul_right, mul_right_comm u, mul_assoc v, ← hs, add_mul]
  apply (Nat.dist.triangle_inequality _ (v*j*p^e) _).trans_lt
  rw [Nat.dist_mul_right, mul_assoc v, Nat.dist_mul_left]
  exact Nat.add_lt_add (Nat.mul_lt_mul_of_pos_right hgap ht')
    ((Nat.mul_le_mul_left v hdist.le).trans_lt (Nat.mul_lt_mul_of_pos_right hv ht'))

variable {q : ℕ}

omit [Fact p.Prime] in
private theorem lift_order_eq (hq : q.Prime) (hpq : p.Coprime q)
    (hsmall : orderOf (ZMod.unitOfCoprime p (hpq.pow_right 2)) < q) :
    orderOf (ZMod.unitOfCoprime p (hpq.pow_right 2)) =
      orderOf (ZMod.unitOfCoprime p hpq) := by
  have : NeZero q := ⟨hq.ne_zero⟩
  let f := orderOf (ZMod.unitOfCoprime p hpq)
  let t := orderOf (ZMod.unitOfCoprime p (hpq.pow_right 2))
  have ht : (p : ZMod (q^2)) ^ t = 1 := by
    simpa only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] using
      Units.val_inj.mpr (pow_orderOf_eq_one (ZMod.unitOfCoprime p (hpq.pow_right 2)))
  have hf : (p : ZMod q) ^ f = 1 := by
    simpa only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] using
      Units.val_inj.mpr (pow_orderOf_eq_one (ZMod.unitOfCoprime p hpq))
  change t = f
  apply Nat.dvd_antisymm
  · let S := ∑ i ∈ Finset.range t, (p^f)^i
    have hcop : ¬ q ∣ S := by
      rw [← ZMod.natCast_eq_zero_iff]
      have he : (S : ZMod q) = t := by simp [S, Nat.cast_sum, hf]
      rw [he, ZMod.natCast_eq_zero_iff]
      exact fun h => hsmall.not_ge (Nat.le_of_dvd (orderOf_pos _) h)
    have he : (S : ZMod (q^2)) * ((p : ZMod (q^2)) ^ f - 1) = 0 := by
      simp only [S, Nat.cast_sum, Nat.cast_pow, geom_sum_mul]
      rw [← pow_mul, mul_comm f t,
        pow_mul, ht, one_pow, sub_self]
    have hunit := (ZMod.isUnit_iff_coprime S (q^2)).mpr (hq.coprime_pow_of_not_dvd hcop)
    refine orderOf_dvd_iff_pow_eq_one.mpr (Units.ext ?_)
    rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one]
    exact sub_eq_zero.mp (hunit.mul_right_inj.mp (he.trans (mul_zero _).symm))
  · refine orderOf_dvd_iff_pow_eq_one.mpr (Units.ext ?_)
    rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one, ← Nat.cast_pow,
      ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff] at ht
    exact ht.of_dvd (dvd_pow_self q (by decide : 2 ≠ 0))

/-- A prime through a prime-square degree that divides both actual layers
needs two distinct factors of the same degree in the short polynomial. -/
theorem common_orders (hq : q.Prime) (hpq : p.Coprime q)
    (he : 0 < e) (hl : p ^ e ≤ q^2) (hu : q^2 < p ^ (e + 1))
    (hr : (p : ℤ) ∣ (cyclotomic q ℤ).resultant (integralPoly (q^2) (denominator (q^2))))
    (hs : (p : ℤ) ∣ (cyclotomic (q^2) ℤ).resultant (integralPoly (q^2) (denominator (q^2)))) :
    let f := orderOf (ZMod.unitOfCoprime p hpq)
    orderOf (ZMod.unitOfCoprime p (hpq.pow_right 2)) = f ∧
    f ∣ q-1 ∧ 2 < f ∧ 2 * f < q^2 / p^e := by
  have : Fact q.Prime := ⟨hq⟩
  have hq1 := hq.one_lt
  have hq2 : q < q^2 := by nlinarith
  have hp := (Fact.out : p.Prime)
  have ht : 0 < p^e := Nat.pow_pos hp.pos
  have hpe : p ≤ p^e := Nat.le_self_pow he.ne' _
  have hjp : q^2 / p^e < p := by
    rw [Nat.div_lt_iff_lt_mul ht, mul_comm]
    rwa [pow_succ] at hu
  have hjq : q^2 / p^e < q := by
    rcases le_or_gt p q with h | h
    · exact hjp.trans_le h
    rw [Nat.div_lt_iff_lt_mul ht, sq]
    exact Nat.mul_lt_mul_of_pos_left (h.trans_le hpe) hq.pos
  obtain ⟨R, hR, hRq, hRc, hdeg⟩ := actual_factor hq1 hpq he hl hu rfl hr
  obtain ⟨S, hS, hSq, hSc, hdeg'⟩ :=
    actual_factor (hq1.trans hq2) (hpq.pow_right 2) he hl hu rfl hs
  have hc := core_degree (p := p) (Nat.div_pos hl ht)
  have heq := lift_order_eq hq hpq (hdeg' ▸ ((natDegree_le_of_dvd hSc hc.1).trans_lt
    (hc.2.trans hjq)))
  have hcop : IsCoprime R S := by
    apply hR.coprime_iff_not_dvd.mpr
    intro h
    have hn : ((q^2 : ℕ) : ZMod p) ≠ 0 :=
      fun hz => hp.coprime_iff_not_dvd.mp (hpq.pow_right 2) ((ZMod.natCast_eq_zero_iff _ _).mp hz)
    have hsf : Squarefree ((X : (ZMod p)[X])^(q^2) - 1) := by
      simpa only [C_1] using (separable_X_pow_sub_C 1 hn one_ne_zero).squarefree
    apply hR.not_isUnit
    exact hsf R ((mul_dvd_mul (hRq.trans (cyclotomic.dvd_X_pow_sub_one q _))
      (h.trans hSq)).trans (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd _
        (Nat.mem_properDivisors.mpr ⟨dvd_pow_self q (by decide : 2 ≠ 0), hq2⟩)))
  have hsum := (natDegree_le_of_dvd (hcop.mul_dvd hRc hSc) hc.1).trans_lt hc.2
  rw [natDegree_mul hR.ne_zero hS.ne_zero, hdeg, hdeg', heq, ← two_mul] at hsum
  refine ⟨heq, ZMod.orderOf_units_dvd_card_sub_one _, ?_, hsum⟩
  let f := orderOf (ZMod.unitOfCoprime p hpq)
  have hf : 0 < f := orderOf_pos _
  have hsmall : p + 1 < q^2 := by
    have hy : 3 ≤ q^2 / p^e := by change 2 * f < _ at hsum; omega
    have hz := (Nat.le_div_iff_mul_le ht).mp hy
    omega
  have hpow : (p : ZMod (q^2)) ^ f = 1 := by
    have h := Units.val_inj.mpr (pow_orderOf_eq_one (ZMod.unitOfCoprime p (hpq.pow_right 2)))
    rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one, heq] at h
    exact h
  have hn : (p : ZMod q) ≠ 1 := by
    intro h
    have hf1 : f = 1 := orderOf_eq_one_iff.mpr (Units.ext (by
      rw [ZMod.coe_unitOfCoprime, Units.val_one, h]))
    rw [hf1, pow_one, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff, Nat.ModEq,
      Nat.mod_eq_of_lt (show p < q^2 by omega), Nat.mod_eq_of_lt (show 1 < q^2 by omega)] at hpow
    exact hp.ne_one hpow
  change 2 < f
  by_contra! hh
  have hf2 : f = 2 := by
    have h1 : f ≠ 1 := fun h => hn (by
      simpa only [ZMod.coe_unitOfCoprime, Units.val_one] using Units.val_inj.mpr
        (orderOf_eq_one_iff.mp (show orderOf (ZMod.unitOfCoprime p hpq) = 1 from h)))
    omega
  have hunit : IsUnit ((p : ZMod (q^2)) - 1) := by
    have hpos := hp.pos
    have hn' : ¬ q ∣ p-1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, sub_eq_zero]
      exact hn
    have h := (ZMod.isUnit_iff_coprime (p-1) (q^2)).mpr (hq.coprime_pow_of_not_dvd hn')
    rwa [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at h
  have he : (p : ZMod (q^2)) + 1 = 0 := by
    apply hunit.mul_right_inj.mp
    rw [hf2] at hpow
    rw [mul_zero, mul_comm, ← sq_sub_sq, one_pow, hpow, sub_self]
  rw [← Nat.cast_one, ← Nat.cast_add, ZMod.natCast_eq_zero_iff] at he
  exact hsmall.not_ge (Nat.le_of_dvd (by omega) he)

end Yamamura.Research.HarmonicOrbitJets
