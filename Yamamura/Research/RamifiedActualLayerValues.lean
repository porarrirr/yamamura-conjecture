module

public import Yamamura.Research.RamifiedActualLayerPartition
public import Yamamura.Research.RamifiedFirstVariableLayer
import Mathlib.Tactic.Ring

public noncomputable section

open Finset Polynomial

namespace Yamamura.Research.RamifiedActualLayerValues

open RamifiedActualLayerPartition RamifiedLayerIndex

variable {A E : Type*} [CommRing A] [Field E]

/-- A unit layer after grouping by the first digit, but before
specializing the ramified variable. -/
def weightedUnitPoly (p P M : ℕ) (w : A) (f : ℕ → A) : A[X] :=
  ∑ b ∈ (range P).filter (fun j => ¬ p ∣ j),
    C (∑ a ∈ range M, (w^P)^a*f (b+P*a)) * (C (w^b)*(X^b-1))

/-- Exact identification of the unit-denominator part of the original
critical value with a weighted polynomial evaluation. -/
theorem unitDiff_eq_eval {p P : ℕ} (hP : 0 < P) (hpd : p ∣ P)
    (M : ℕ) (inc : A →+* E) (w : A) {t : E} (ht : t^P = 1)
    (f : ℕ → A) (hf : ∀ j, ¬ p ∣ j → (j : A)*f j = 1) :
    unitDiff p (P*M) (inc w) t =
      ((weightedUnitPoly p P M w f).map inc).eval t := by
  have hPM : p ∣ P*M := dvd_mul_of_dvd_left hpd _
  have hset : (range (P*M+1)).filter (fun j => ¬ p ∣ j) =
      (range (P*M)).filter (fun j => ¬ p ∣ j) := by
    ext j
    simp only [mem_filter,mem_range]
    constructor
    · rintro ⟨hlt,hn⟩
      have hne : j ≠ P*M := fun he => hn (he.symm ▸ hPM)
      exact ⟨by omega,hn⟩
    · rintro ⟨hlt,hn⟩
      exact ⟨by omega,hn⟩
  unfold unitDiff
  rw [hset]
  calc
    _ = ∑ a ∈ (range (P*M)).filter (fun j => ¬ p ∣ j),
        ((inc w*t)^a-(inc w)^a)*inc (f a) := by
      refine sum_congr rfl fun a ha => ?_
      have he := congrArg inc (hf a (mem_filter.mp ha).2)
      simp only [map_mul,map_natCast,map_one] at he
      rw [eq_inv_of_mul_eq_one_right he,div_eq_mul_inv]
    _ = ∑ b ∈ (range P).filter (fun j => ¬ p ∣ j),
        ((inc w)^b * (t^b-1)) *
          (∑ a ∈ range M, ((inc w)^P)^a*inc (f (b+P*a))) :=
      sum_twisted_unit_blocks hP hpd M (inc w) t ht (inc ∘ f)
    _ = _ := by
      rw [weightedUnitPoly,Polynomial.map_sum,eval_finsetSum]
      refine sum_congr rfl fun b hb => ?_
      simp only [Polynomial.map_mul,map_C,Polynomial.map_sub,Polynomial.map_pow,
        map_X,Polynomial.map_one,eval_mul,eval_C,eval_sub,eval_pow,eval_X,eval_one,
        map_sum,map_mul,map_pow,Polynomial.map_sum,eval_finsetSum]
      ring


private theorem pow_parameters {p j : ℕ} (hp : 0 < p) (hj : 1 ≤ j) :
    0 < p^j ∧ p ∣ p^j :=
  ⟨pow_pos hp _, ⟨p^(j-1), by rw [← pow_succ', Nat.sub_add_cancel hj]⟩⟩

private theorem unit_block_inverse {p P b : ℕ} (hpd : p ∣ P)
    (hb : ¬ p ∣ b) (f : ℕ → A) (hf : ∀ j, ¬ p ∣ j → (j : A)*f j = 1)
    (a : ℕ) : ((b : A)+(P : A)*(a : A))*f (b+P*a) = 1 := by
  have hd : ¬ p ∣ b+P*a := fun h => hb ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hpd _)).mpr h)
  simpa only [Nat.cast_add,Nat.cast_mul] using hf _ hd

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

/-- Integral bound for any actual weighted unit layer. -/
theorem valuation_actual_unit_layer_le (v : Valuation E Γ) (inc : A →+* E)
    {p j : ℕ} (hp : 0 < p) (hj : 1 ≤ j) (n d : ℕ) (w : A) {t : E}
    (ht : t^(p^j) = 1) (htv : v t ≤ 1)
    (hu : (w^(p^j))^(n*p^d) = 1) (hu1 : IsUnit (1-w^(p^j)))
    (hxu : v (inc (1-w^(p^j))) = 1)
    (f : ℕ → A) (hf : ∀ j, ¬p ∣ j → (j : A)*f j = 1)
    (hint : ∀ a, v (inc a) ≤ 1) :
    v (unitDiff p (n*p^(j+d)) (inc w) t) ≤ (v (p : E))^(j+d) := by
  obtain ⟨hP,hpd⟩ := pow_parameters hp hj
  rw [show n*p^(j+d) = (p^j)*(n*p^d) by rw [pow_add]; ring,
    unitDiff_eq_eval hP hpd (n*p^d) inc w ht f hf]
  apply RamifiedFirstVariableLayer.valuation_weighted_layer_le v inc
    ((range (p^j)).filter (fun b => ¬p ∣ b)) (fun b => (b : A)) f
    (fun b => C (w^b)*(X^b-1)) (w^(p^j)) n p j d
    (fun b a => f (b+p^j*a)) hj
  · intro b hb
    exact hf _ (mem_filter.mp hb).2
  · exact hu
  · exact hu1
  · exact hxu
  · intro b hb a ha
    simpa only [Nat.cast_pow] using unit_block_inverse hpd (mem_filter.mp hb).2 f hf a
  · exact htv
  · exact hint

private theorem firstLayer_eq_weightedUnitPoly {p : ℕ} (n d : ℕ)
    (w : A) (f : ℕ → A) :
    weightedUnitPoly p p (n*p^d) w f =
      RamifiedFirstVariableLayer.firstLayer (w^p) w n p d
        (fun i a => f (i+1+p*a)) := by
  have hs : (range p).filter (fun b => ¬p ∣ b) = Ico 1 p := by
    ext b
    rw [mem_filter,mem_range,mem_Ico]
    constructor
    · rintro ⟨hlt,hd⟩
      exact ⟨Nat.pos_of_ne_zero (fun hz => hd (hz ▸ dvd_zero _)),hlt⟩
    · rintro ⟨hpos,hlt⟩
      exact ⟨hlt,fun hd => (Nat.not_le_of_lt hlt) (Nat.le_of_dvd hpos hd)⟩
  rw [weightedUnitPoly,hs]
  rw [sum_Ico_eq_sum_range]
  simp [RamifiedFirstVariableLayer.firstLayer, Nat.add_comm]

variable {K : Type*} [Field K]

/-- The first actual unit layer has the fractional term, with the same
index k as the finite logarithm. No evaluation identities are assumed. -/
theorem valuation_actual_first_unit_layer {p : ℕ} [CharP K p]
    (v : Valuation E Γ) (inc : A →+* E) (res : A →+* K) (hp : p.Prime) (h3 : 3≤p)
    (n d : ℕ) (w : A) {t : E} (ht : t^p = 1)
    (hu : (w^p)^(n*p^d) = 1) (hu1 : IsUnit (1-w^p)) (hur : res (w^p) ≠ 1)
    (hw0 : res w ≠ 0) (hw1 : res w ≠ 1) (hnp : (n : K) ≠ 0)
    (h0 : 0 < v (t-1)) (h1 : v (t-1) < 1)
    (hpv : v (p : E) = (v (t-1))^(p-1))
    (f : ℕ → A) (hf : ∀ j, ¬p ∣ j → (j : A)*f j = 1)
    (hint : ∀ a, v (inc a) ≤ 1)
    (hdiv : ∀ a, res a = 0 → v (inc a) ≤ v (p : E))
    (hunit : ∀ a, res a ≠ 0 → v (inc a) = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧ k < p-1 ∧
      v (unitDiff p (n*p^(d+1)) (inc w) t) =
        (v (p : E))^(1+d)*(v (t-1))^k ∧
      k = RamifiedCubicCutoff.cutoffIndex p (res w) := by
  rw [show n*p^(d+1) = p*(n*p^d) by rw [pow_succ]; ring,
    unitDiff_eq_eval hp.pos (dvd_refl p) (n*p^d) inc w ht f hf,
    firstLayer_eq_weightedUnitPoly n d w f]
  have hnot (i : ℕ) (hi : i ∈ range (p-1)) : ¬p ∣ i+1 := by
    have : i+1 < p := by have := mem_range.mp hi; omega
    exact fun h => (Nat.not_le_of_lt this) (Nat.le_of_dvd (Nat.succ_pos _) h)
  obtain ⟨k,hk1,hk3,hkp,hv,hki⟩ := RamifiedFirstVariableLayer.valuation_first_layer
    v hp h3 inc res (w^p) w n d (fun i => f (i+1)) (fun i a => f (i+1+p*a))
    hw0 hw1 hnp hu hu1 hur (fun i hi => hf _ (hnot i hi))
    (fun i hi a ha => unit_block_inverse (dvd_refl p) (hnot i hi) f hf a)
    h0 h1 hpv hint hdiv hunit
  rw [show (1:E)+(t-1)=t by ring] at hv
  exact ⟨k,hk1,hk3,hkp,hv,hki⟩

end Yamamura.Research.RamifiedActualLayerValues
