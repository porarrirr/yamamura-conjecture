import Yamamura.Research.WeilSplit

/-! # A single conductor-uniform obstruction (#872)

For all primitive characters of conductor d > 1, the moment
∑ mρ (1+γ²) |F(ρ−1/2)| is O(1+log d), with an absolute constant
and all multiplicities retained.  Consequently a large positive
packet requires a positive subpacket satisfying the *joint* constraint
(1+γ²) exp(min(β,1−β) log n) ≤ C (1+log d).
Both the cubic transform and the uniform unit-height count are proved
in this source tree. No zero-free region or GRH is assumed here. -/

noncomputable section
namespace Yamamura.Research.WeilHeight

open Real Filter Topology MeasureTheory QuadraticCharacters CubicTest
  EffectiveGrhNonsquare GlobalReduction WeilNormalization WeilNonreal WeilPacket WeilSplit

variable {d : ℕ} [NeZero d]

lemma spline_l1 {z : ℂ} (hz : |z.re| ≤ 1/2) : ‖laplace spline z‖ ≤ 1 := by
  let g (x : ℝ) := Complex.exp (z*x) * (spline x : ℂ)
  have heq : laplace spline z = ∫ x in Set.Ioc (-1/3 : ℝ) (1/3), g x := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hh : 1/3 ≤ |x| := by
      by_contra! h
      exact hx ⟨by linarith [(abs_lt.mp h).1], by linarith [(abs_lt.mp h).2]⟩
    simp [g,spline_outside hh]
  rw [heq]
  apply le_trans (norm_setIntegral_le_of_norm_le_const (C := 1) (by simp) ?_)
  · rw [Real.volume_real_Ioc_of_le (by norm_num)]
    norm_num
  intro x hx
  have hx' : |x| ≤ 1/3 := abs_le.mpr ⟨by linarith [hx.1],hx.2⟩
  have hex : exp ((z*x).re) ≤ 3 := by
    apply le_trans _ (show exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9])
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact (mul_le_mul hz hx' (abs_nonneg _) (by norm_num)).trans (by norm_num)
  unfold g
  rw [norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (spline_bounds x).1]
  exact (mul_le_mul hex (spline_bounds x).2.1 (spline_bounds x).1 (by norm_num)).trans
    (by norm_num)

lemma spline_decay {z : ℂ} (hz : |z.re| ≤ 1/2) :
    (1 + z.im^2)^2 * ‖laplace spline z‖ ≤ 13826 := by
  have h1 : ‖Complex.exp (z/6)‖ ≤ 3 := by
    rw [Complex.norm_exp,Complex.div_ofNat_re]
    exact le_trans (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hz).2]) : exp _ ≤ exp 1)
      (by linarith [Real.exp_one_lt_d9])
  have h2 : ‖Complex.exp (-(z/6))‖ ≤ 3 := by
    rw [Complex.norm_exp,Complex.neg_re,Complex.div_ofNat_re]
    exact le_trans (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hz).1]) : exp _ ≤ exp 1)
      (by linarith [Real.exp_one_lt_d9])
  have h3 : ‖Complex.exp (z/6) + Complex.exp (-(z/6)) - 2‖ ≤ 8 := by
    apply le_trans (norm_sub_le _ _)
    apply le_trans (add_le_add (norm_add_le _ _) (le_refl _))
    norm_num
    linarith
  have h4 : ‖z‖^4 * ‖laplace spline z‖ ≤ 6912 := by
    rw [← norm_pow, ← norm_mul, laplace_spline, norm_mul, norm_pow]
    norm_num
    linarith [pow_le_pow_left₀ (norm_nonneg _) h3 2]
  have him : z.im^4 ≤ ‖z‖^4 := by
    simpa only [Even.pow_abs (show Even (4:ℕ) by decide)] using
      (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm z) 4)
  have hm : (1 + z.im^2)^2 ≤ 2 * (1 + ‖z‖^4) := by
    nlinarith only [him,sq_nonneg (z.im^2-1)]
  apply le_trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
  linarith only [spline_l1 hz,h4]

def multiplicity (χ : DirichletCharacter ℂ d) (s : Zero χ) : ℕ :=
  (analyticOrderAt (DirichletCharacter.LFunction χ) s.val).toNat

def cost (χ : DirichletCharacter ℂ d) (s : Zero χ) : ℝ :=
  (1 + s.val.im^2) * amplitude χ s

lemma amplitude_eq (χ : DirichletCharacter ℂ d) (s : Zero χ) :
    amplitude χ s = (multiplicity χ s:ℝ) * ‖laplace spline (s.val-1/2)‖ := by
  unfold amplitude coeff summand
  rw [ft_zero_argument,norm_mul,Complex.norm_natCast]
  rfl

lemma cost_bound (χ : DirichletCharacter ℂ d) (s : Zero χ) :
    (1 + s.val.im^2) * cost χ s ≤ 13826 * (multiplicity χ s:ℝ) := by
  have hz : |(s.val-1/2).re| ≤ 1/2 := by
    simp only [Complex.sub_re,Complex.div_ofNat_re,Complex.one_re]
    exact abs_le.mpr ⟨by linarith [s.property.1], by linarith [s.property.2.1]⟩
  have hb := spline_decay hz
  simp only [Complex.sub_im,Complex.div_ofNat_im,Complex.one_im,zero_div,sub_zero] at hb
  unfold cost
  rw [amplitude_eq]
  calc
    _ = ((1 + s.val.im^2)^2 * ‖laplace spline (s.val-1/2)‖) *
        (multiplicity χ s:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)

/-- The local count uses a single constant before absorbing d into the logarithm.
We apply it to finite sets directly; no summation-order assumption is made. -/
theorem uniform_local_count :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d),
      1 < d → χ.IsPrimitive →
      Zeta23.Tail.LocalCount (fun s : Zero χ => s.val.im) (multiplicity χ)
        (A * (1 + log d)) := by
  obtain ⟨A,hA,h⟩ := Zeta23.ThmE.localCountChi_uniform_proof
  refine ⟨A,hA,?_⟩
  intro d _ χ hd hp
  let hs := Zeta23.ThmE.LSeam_of hd hp
  let Z := Zeta23.ThmE.LZeros hs
  have hlog : 0 ≤ log d := Real.log_nonneg (by exact_mod_cast hd.le)
  have ha : 1 ≤ A * (1 + log d) := one_le_mul_of_one_le_of_one_le hA (by linarith)
  have hc : ∀ t : ℝ, (Z.N t (t+1):ℝ) ≤ A * (1 + log d) * log (|t|+3) := by
    intro t
    have ht : 1 ≤ log (|t| + 3) := by
      rw [← Real.log_exp 1]
      apply Real.log_le_log (Real.exp_pos 1)
      linarith [abs_nonneg t,Real.exp_one_lt_d9]
    have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
    rw [show Z.N t (t+1) = Zeta23.ThmE.NcountL χ t (t+1) from
      Zeta23.ThmE.LZeros_N hs _ _]
    apply le_trans (h d χ hd hp t)
    rw [Real.log_mul hd'.ne' (by positivity), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    nlinarith only [ht, hlog]
  have hwin := Zeta23.Tail.LocalCount.ofWindowCount Z ha hc
  refine ⟨ha, ?_⟩
  intro t S hS
  let e : Zero χ ↪ Z.carrier := (zerosEquiv χ).toEmbedding
  have hm := hwin.window t (S.map e) (by
    intro z hz
    obtain ⟨s,hs',rfl⟩ := Finset.mem_map.mp hz
    exact hS s hs')
  rw [Finset.sum_map] at hm
  exact hm

lemma cost_window (χ : DirichletCharacter ℂ d) {A : ℝ}
    (hwin : Zeta23.Tail.LocalCount (fun s : Zero χ => s.val.im) (multiplicity χ) A)
    (S : Finset (Zero χ)) (k : ℤ)
    (h : ∀ s ∈ S, (k:ℝ) < s.val.im ∧ s.val.im ≤ (k:ℝ) + 1) :
    (∑ s ∈ S, cost χ s) ≤ (55304 * A) * (log (|(k:ℝ)| + 3) / (1 + (k:ℝ)^2)) := by
  have hsum := hwin.window k S h
  calc
    _ ≤ ∑ s ∈ S, (55304 / (1 + (k:ℝ)^2)) * (multiplicity χ s:ℝ) := by
      apply Finset.sum_le_sum
      intro s hs
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have hu := Zeta23.WeilEF.one_add_sq_ge (h s hs).1 (h s hs).2
      have hcost : 0 ≤ cost χ s := by unfold cost amplitude; positivity
      linarith only [mul_le_mul_of_nonneg_right hu hcost, cost_bound χ s]
    _ = (55304 / (1 + (k:ℝ)^2)) * ∑ s ∈ S, (multiplicity χ s:ℝ) := by
      rw [Finset.mul_sum]
    _ ≤ (55304 / (1 + (k:ℝ)^2)) * (A * log (|(k:ℝ)| + 3)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

lemma cost_sum (χ : DirichletCharacter ℂ d) {A : ℝ}
    (hwin : Zeta23.Tail.LocalCount (fun s : Zero χ => s.val.im) (multiplicity χ) A)
    (S : Finset (Zero χ)) :
    ∑ s ∈ S, cost χ s ≤ 55304 * A * Zeta23.WeilEF.totalWeight := by
  classical
  let κ (s : Zero χ) := Zeta23.WeilEF.key s.val.im
  rw [← Finset.sum_fiberwise_of_maps_to (g := κ) (t := S.image κ)
    (fun _ hs => Finset.mem_image_of_mem κ hs)]
  calc
    _ ≤ ∑ k ∈ S.image κ, 55304 * A * (log (|(k:ℝ)| + 3) / (1 + (k:ℝ)^2)) := by
      apply Finset.sum_le_sum
      intro k _
      apply cost_window χ hwin
      intro s hs
      rw [← (Finset.mem_filter.mp hs).2]
      exact ⟨Zeta23.WeilEF.key_lt _, Zeta23.WeilEF.le_key_add_one _⟩
    _ = 55304 * A * ∑ k ∈ S.image κ, (log (|(k:ℝ)| + 3) / (1 + (k:ℝ)^2)) := by
      rw [Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (by linarith [hwin.one_le]))
      exact Zeta23.WeilEF.summable_weight.sum_le_tsum _ fun k _ =>
        div_nonneg (Real.log_nonneg (by linarith [abs_nonneg (k:ℝ)])) (by positivity)

/-- A uniform quadratic height moment of the cubic Laplace transform,
valid for every primitive character of conductor greater than one. -/
theorem uniform_moment :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d),
      1 < d → χ.IsPrimitive → ∀ S : Finset (Zero χ),
      ∑ s ∈ S, cost χ s ≤ C * (1 + log d) := by
  obtain ⟨A,_,ha⟩ := uniform_local_count
  refine ⟨max 1 (55304 * A * Zeta23.WeilEF.totalWeight),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro d _ χ hd hp S
  apply le_trans (cost_sum χ (ha d χ hd hp) S)
  rw [show 55304 * (A * (1 + log d)) * Zeta23.WeilEF.totalWeight =
    (55304 * A * Zeta23.WeilEF.totalWeight) * (1 + log d) by ring]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _)
    (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hd.le)))

/-- A combined distance/height functional. The gap is between a zero and
the nearer edge, not its horizontal displacement from the critical line. -/
def price (n : ℕ) (z : ℂ) := (1 + z.im^2) * exp (gap z * log n)

lemma price_weight (χ : DirichletCharacter ℂ d) (n : ℕ) (s : Zero χ) :
    price n s.val * weight χ n s = cost χ s := by
  unfold price weight cost
  rw [neg_mul, Real.exp_neg]
  field_simp

/-- More than half the original defect threshold must come from near-edge
low zeros. The finset contains only positive original defects. -/
theorem near_subpacket :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d),
      1 < d → χ.IsPrimitive → ∀ (ε : ℝ) (n : ℕ), |ε| ≤ 1 → 2 ≤ n → Packet χ ε n →
      ∃ S : Finset (Zero χ),
        (∀ s ∈ S, s.val.im ≠ 0 ∧ s.val.re ≠ 1/2 ∧ 0 < defect χ ε n s ∧
          price n s.val < C * (1 + log d)) ∧
        (3/800 : ℝ) * √(n:ℝ) < ∑ s ∈ S, defect χ ε n s := by
  classical
  obtain ⟨C,hC,hc⟩ := uniform_moment
  refine ⟨(3200/3)*C,by positivity,?_⟩
  intro d _ χ hd hp ε n hε hn h
  obtain ⟨S,hS,hwt⟩ := h
  let R := (3200/3)*C*(1 + log d)
  let low (s : Zero χ) := price n s.val < R
  have hr : 0 < R := by
    have := Real.log_nonneg (show 1 ≤ (d:ℝ) by exact_mod_cast hd.le)
    unfold R
    positivity
  have hhigh : ∑ s ∈ S with ¬ low s, weight χ n s ≤ 3/3200 := by
    apply le_of_mul_le_mul_left _ hr
    calc
      _ = ∑ s ∈ S with ¬ low s, R * weight χ n s := Finset.mul_sum _ _ _
      _ ≤ ∑ s ∈ S with ¬ low s, cost χ s := by
        apply Finset.sum_le_sum
        intro s hs
        rw [← price_weight χ n s]
        exact mul_le_mul_of_nonneg_right (le_of_not_gt (Finset.mem_filter.mp hs).2)
          (weight_nonneg χ n s)
      _ ≤ C * (1 + log d) := hc d χ hd hp _
      _ = R * (3/3200) := by unfold R; ring
  refine ⟨S.filter low,?_,?_⟩
  · intro s hs
    obtain ⟨hs',hc'⟩ := Finset.mem_filter.mp hs
    obtain ⟨hi,ho,hpos⟩ := hS s hs'
    exact ⟨hi,ho,hpos,hc'⟩
  have hh : ∑ s ∈ S with ¬ low s, defect χ ε n s ≤ (3/800 : ℝ) * √(n:ℝ) := by
    calc
      _ ≤ ∑ s ∈ S with ¬ low s, (4 * √(n:ℝ)) * weight χ n s :=
        Finset.sum_le_sum fun s _ => defect_le χ hε hn s
      _ = (4 * √(n:ℝ)) * ∑ s ∈ S with ¬ low s, weight χ n s := by rw [Finset.mul_sum]
      _ ≤ (4 * √(n:ℝ)) * (3/3200) := mul_le_mul_of_nonneg_left hhigh (by positivity)
      _ = _ := by ring
  rw [← Finset.sum_filter_add_sum_filter_not S low] at hwt
  linarith only [hwt,hh]

/-- Functional equation on the even quadratic factor.
Reflection reverses the sign of the ordinate, hence preserves its cost. -/
lemma reflected_price (χ : DirichletCharacter ℂ d) (hp : χ.IsPrimitive)
    (hq : χ.IsQuadratic) (he : χ.Even) (n : ℕ) (s : Zero χ)
    (hi : s.val.im ≠ 0) (ho : s.val.re ≠ 1/2) :
    ∃ z : ℂ, z.im ≠ 0 ∧ 1/2 < z.re ∧ z.re < 1 ∧ DirichletCharacter.LFunction χ z = 0 ∧
      (1 + z.im^2) * exp ((1 - z.re) * log n) = price n s.val := by
  rcases lt_or_gt_of_ne ho with hl | hg
  · have h1 : 1/2 < (1-s.val).re := by rw [Complex.sub_re,Complex.one_re]; linarith
    have h2 : (1-s.val).re < 1 := by rw [Complex.sub_re,Complex.one_re]; linarith [s.property.1]
    refine ⟨1-s.val,by simpa using hi,h1,h2,reflect_zero χ hp hq he s,?_⟩
    unfold price gap
    rw [Complex.sub_im, Complex.one_im, zero_sub, neg_sq,
      Complex.sub_re, Complex.one_re, abs_of_neg (sub_neg.mpr hl)]
    ring_nf
  · refine ⟨s.val,hi,hg,s.property.2.1,s.property.2.2,?_⟩
    unfold price gap
    rw [abs_of_pos (sub_pos.mpr hg)]
    ring_nf

def Edge (C : ℝ) (d n : ℕ) (hd : 1 < d) : Prop :=
  let _ : NeZero d := ⟨by omega⟩
  ∃ z : ℂ, z.im ≠ 0 ∧ 1/2 < z.re ∧ z.re < 1 ∧
    DirichletCharacter.LFunction (jacobiCharacter d hd) z = 0 ∧
    (1 + z.im^2) * exp ((1 - z.re) * log n) < C * (1 + log d)

theorem jacobi_edge :
    ∃ C : ℝ, 0 < C ∧ ∀ (d n : ℕ) (hd : 1 < d), Squarefree d → d % 4 = 1 →
      2 ≤ n → JacobiPacket d n hd → Edge C d n hd := by
  obtain ⟨C,hC,hc⟩ := near_subpacket
  refine ⟨C,hC,?_⟩
  intro d n hd hs h4 hn h
  let _ : NeZero d := ⟨by omega⟩
  have ho : Odd d := Nat.odd_iff.mpr (by omega)
  have hp := jacobiCharacter_isPrimitive hd hs ho
  obtain ⟨S,hS,hwt⟩ := hc d (jacobiCharacter d hd) hd hp (-1) n (by norm_num) hn h
  obtain ⟨s,hs'⟩ : S.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at hwt
    exact (not_lt_of_ge (show 0 ≤ (3/800 : ℝ) * √(n:ℝ) by positivity)) hwt
  obtain ⟨hi,hg,_,hb⟩ := hS s hs'
  obtain ⟨z,hz,zl,zu,hzero,he⟩ := reflected_price _ hp
    (jacobiCharacter_isQuadratic hd) (jacobiCharacter_even hd h4) n s hi hg
  exact ⟨z,hz,zl,zu,hzero,he.trans_lt hb⟩

/-- The constant is independent of the conductor bound and of the degree. -/
theorem counterexample_edge :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, ∀ᶠ n : ℕ in atTop,
      (∀ m : ℕ, OddSquare.Residual m → n ≠ m^2) →
      ¬ Nonempty ((truncatedLog n).Gal ≃* Equiv.Perm (Fin n)) →
      ∃ (d t : ℕ) (hd : 1 < d), n = d * t^2 ∧ Squarefree d ∧ d % 4 = 1 ∧
        B < d ∧ JacobiPacket d n hd ∧ Edge C d n hd := by
  obtain ⟨C,hC,hc⟩ := jacobi_edge
  refine ⟨C,hC,?_⟩
  intro B
  filter_upwards [counterexample_escape B,eventually_ge_atTop 2] with n h hn
  intro hex hf
  obtain ⟨d,t,hd,hdt,hs,h4,hB,hp,_⟩ := h hex hf
  exact ⟨d,t,hd,hdt,hs,h4,hB,hp,hc d n hd hs h4 hn hp⟩

end Yamamura.Research.WeilHeight
end
