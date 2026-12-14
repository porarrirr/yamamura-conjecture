import Yamamura.Research.WeilSigned

/-! # Required density in a two-sided near-edge zero window (#872)

Write g(ρ) = min(β,1−β).  In the bounded height window of WeilHeight, a
positive packet requires more than exp(u log n / 2) / 48 zeros of gap ≤ u
for some 0 < u < 1/2, counting analytic multiplicities on both sides.
A sufficiently large residual requires the stronger factor 1/12.  This
is an unconditional lower bound, not an upper bound from zero density.
In particular no external zero-density theorem is used or postulated. -/

noncomputable section
namespace Yamamura.Research.WeilRank

open Real Filter Topology MeasureTheory QuadraticCharacters CubicTest
  EffectiveGrhNonsquare GlobalReduction WeilNormalization WeilNonreal WeilPacket WeilSplit
  WeilHeight WeilSigned

variable {d : ℕ} [NeZero d]

def massOf (χ : DirichletCharacter ℂ d) (S : Finset (Zero χ)) : ℝ :=
  ∑ s ∈ S, (multiplicity χ s:ℝ)

def through (χ : DirichletCharacter ℂ d) (S : Finset (Zero χ)) (u : ℝ) : Finset (Zero χ) :=
  S.filter fun s => gap s.val ≤ u

lemma mass_nonneg (χ : DirichletCharacter ℂ d) (S : Finset (Zero χ)) :
    0 ≤ massOf χ S := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

lemma through_mono (χ : DirichletCharacter ℂ d) {S T : Finset (Zero χ)} (h : T ⊆ S)
    (u : ℝ) : massOf χ (through χ T u) ≤ massOf χ (through χ S u) := by
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.cast_nonneg _)
  intro s hs
  obtain ⟨ht,hg⟩ := Finset.mem_filter.mp hs
  exact Finset.mem_filter.mpr ⟨h ht,hg⟩

lemma weight_decay (χ : DirichletCharacter ℂ d) (n : ℕ) (s : Zero χ) :
    weight χ n s ≤ (multiplicity χ s:ℝ) / exp (gap s.val * log n) := by
  have hz : |(s.val-1/2).re| ≤ 1/2 := by
    rw [Complex.sub_re,Complex.div_ofNat_re,Complex.one_re]
    exact abs_le.mpr ⟨by linarith [s.property.1],by linarith [s.property.2.1]⟩
  unfold weight
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,amplitude_eq]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (spline_l1 hz)) (exp_pos _).le

lemma rank_step {x m E c : ℝ} (hx : 0 ≤ x) (hm : 1 ≤ m) (hE : 0 < E)
    (hb : (x + m)^2 ≤ c * E) :
    2*c*(1 - 1/(1+x)) + m/E ≤ 2*c*(1 - 1/(1+(x+m))) := by
  have hm0 : 0 < m := by linarith
  have hp : (1+x)*(1+(x+m)) ≤ 2*c*E := by
    calc
      _ ≤ (x+m)*(2*(x+m)) := mul_le_mul (by linarith) (by linarith)
        (by positivity) (by positivity)
      _ = 2*(x+m)^2 := by ring
      _ ≤ 2*(c*E) := mul_le_mul_of_nonneg_left hb (by norm_num)
      _ = _ := by ring
  have hden : 0 < 1 + (x + m) := by positivity
  have hden' : 0 < 1 + x := by positivity
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hp hm0.le]

/-- Remove one maximal gap at a time. Equal gaps are not ordered by an
arbitrary tie-break: their rank in each set is the full inclusive mass
through the common endpoint, which can only decrease on erasure. -/
theorem ranked_sum (χ : DirichletCharacter ℂ d) (hd : 1 < d) (hp : χ.IsPrimitive)
    (n : ℕ) {c : ℝ} (S : Finset (Zero χ))
    (h : ∀ s ∈ S, massOf χ (through χ S (gap s.val)) ^ 2 ≤ c * exp (gap s.val * log n)) :
    ∑ s ∈ S, weight χ n s ≤ 2*c*(1 - 1/(1+massOf χ S)) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with hS | hS
    · subst S; simp [massOf]
    obtain ⟨s,hs,hmax⟩ := Finset.exists_max_image S (fun s => gap s.val) hS
    let T := S.erase s
    have hsub : T ⊆ S := Finset.erase_subset _ _
    have hi := ih T (Finset.erase_ssubset hs) (by
      intro z hz
      exact (pow_le_pow_left₀ (mass_nonneg _ _) (through_mono χ hsub (gap z.val)) 2).trans
        (h z (hsub hz)))
    have hm : 1 ≤ (multiplicity χ s:ℝ) := by
      have h' : 1 ≤ multiplicity χ s := Zeta23.ThmE.LSeam_one_le_mult hd hp s.val
        ⟨s.property.2.2,s.property.1,s.property.2.1⟩
      exact_mod_cast h'
    have he : massOf χ S = massOf χ T + (multiplicity χ s:ℝ) :=
      (Finset.sum_erase_add _ _ hs).symm
    have hf : through χ S (gap s.val) = S := Finset.filter_true_of_mem hmax
    have hb := h s hs
    rw [hf,he] at hb
    rw [← Finset.sum_erase_add _ _ hs,he]
    exact (add_le_add hi (weight_decay χ n s)).trans
      (rank_step (mass_nonneg χ T) hm (exp_pos _) hb)

/-- Counts on both sides of the strip, at nonreal off-line zeros. The
finite support may be a subset; any full count over the same strip is at
least this large. Ties at u are included. -/
def Crowded (D R : ℝ) (χ : DirichletCharacter ℂ d) (n : ℕ) : Prop :=
  ∃ u : ℝ, 0 < u ∧ u < 1/2 ∧ ∃ S : Finset (Zero χ),
    (∀ s ∈ S, window R n s.val ∧ gap s.val ≤ u) ∧
    exp (u * log n / 2) < D * massOf χ S

theorem crowded_of_sum (χ : DirichletCharacter ℂ d) (hd : 1 < d) (hp : χ.IsPrimitive)
    {n : ℕ} (hn : 2 ≤ n) {D R ε : ℝ} (hD : 0 < D) (hε : |ε| ≤ 1)
    (S : Finset (Zero χ)) (hS : ∀ s ∈ S, window R n s.val)
    (h : (8/D^2) * √(n:ℝ) < ∑ s ∈ S, defect χ ε n s) : Crowded D R χ n := by
  by_contra hc
  have hcap (s : Zero χ) (hs : s ∈ S) :
      massOf χ (through χ S (gap s.val)) ^ 2 ≤ (1/D^2) * exp (gap s.val * log n) := by
    have hg : gap s.val < 1/2 := sub_lt_self _ (abs_pos.mpr (sub_ne_zero.mpr (hS s hs).2.1))
    have hle : D * massOf χ (through χ S (gap s.val)) ≤ exp (gap s.val * log n / 2) := by
      by_contra! hh
      apply hc
      refine ⟨gap s.val,gap_pos χ s,hg,through χ S (gap s.val),?_,hh⟩
      intro t ht
      obtain ⟨ht',htg⟩ := Finset.mem_filter.mp ht
      exact ⟨hS t ht',htg⟩
    have hsq := pow_le_pow_left₀ (mul_nonneg hD.le (mass_nonneg _ _)) hle 2
    rw [mul_pow,Real.exp_half,Real.sq_sqrt (exp_pos _).le] at hsq
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),mul_comm]
    exact hsq
  have hb := ranked_sum χ hd hp n S hcap
  have hM := mass_nonneg χ S
  have hwt : ∑ s ∈ S, weight χ n s ≤ 2*(1/D^2) := by
    exact hb.trans (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity)))
  apply (not_lt_of_ge _ h)
  calc
    _ ≤ ∑ s ∈ S, (4 * √(n:ℝ)) * weight χ n s :=
      Finset.sum_le_sum fun s _ => defect_le χ hε hn s
    _ = (4 * √(n:ℝ)) * ∑ s ∈ S, weight χ n s := by rw [Finset.mul_sum]
    _ ≤ (4 * √(n:ℝ)) * (2*(1/D^2)) :=
      mul_le_mul_of_nonneg_left hwt (by positivity)
    _ = _ := by ring

/-- This lower bound is valid for *any* primitive character of conductor
greater than one with a #913 packet, for either sign and all n ≥ 2.
It is separate from the treatment of ζ by the fixed-conductor argument. -/
theorem packet_density :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d),
      1 < d → χ.IsPrimitive → ∀ (ε : ℝ) (n : ℕ), |ε| ≤ 1 → 2 ≤ n →
      Packet χ ε n → Crowded 48 (C * (1 + log d)) χ n := by
  obtain ⟨C,hC,hc⟩ := near_subpacket
  refine ⟨C,hC,?_⟩
  intro d _ χ hd hp ε n hε hn h
  obtain ⟨S,hS,hlarge⟩ := hc d χ hd hp ε n hε hn h
  refine crowded_of_sum χ hd hp hn (by norm_num) hε S ?_ ?_
  · intro s hs
    obtain ⟨hi,ho,_,hr⟩ := hS s hs
    exact ⟨hi,ho,hr⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by norm_num) (sqrt_nonneg _)) hlarge

def DenseJacobi (C : ℝ) (d n : ℕ) (hd : 1 < d) : Prop :=
  let _ : NeZero d := ⟨by omega⟩
  Crowded 12 (C * (1 + log d)) (jacobiCharacter d hd) n

theorem counterexample_density :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, ∀ᶠ n : ℕ in atTop,
      (∀ m : ℕ, OddSquare.Residual m → n ≠ m^2) →
      ¬ Nonempty ((truncatedLog n).Gal ≃* Equiv.Perm (Fin n)) →
      ∃ (d t : ℕ) (hd : 1 < d), n = d * t^2 ∧ Squarefree d ∧ d % 4 = 1 ∧
        B < d ∧ SignedJacobi C d n hd ∧ DenseJacobi C d n hd := by
  obtain ⟨C,hC,hc⟩ := counterexample_signed
  refine ⟨C,hC,?_⟩
  intro B
  filter_upwards [hc B,eventually_ge_atTop 2] with n h hn
  intro hex hf
  obtain ⟨d,t,hd,hdt,hs,h4,hB,hsigned⟩ := h hex hf
  let _ : NeZero d := ⟨by omega⟩
  refine ⟨d,t,hd,hdt,hs,h4,hB,hsigned,?_⟩
  obtain ⟨S,hS,hlarge⟩ := hsigned
  have hp := jacobiCharacter_isPrimitive hd hs (Nat.odd_iff.mpr (by omega))
  refine crowded_of_sum (jacobiCharacter d hd) hd hp hn (D := 12) (ε := -1)
    (by norm_num) (by norm_num) S (fun s hs' => (hS s).mp hs') ?_
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by norm_num) (sqrt_nonneg _)) hlarge

end Yamamura.Research.WeilRank
end
