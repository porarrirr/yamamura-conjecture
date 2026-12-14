import Yamamura.Research.WeilPacket

/-! # Unconditional escape from every bounded conductor set (#872)

A zero's complex coefficient at the fixed cubic spline is absolutely
summable; this is part of the checked C² explicit formula.  After dividing
the shifted test by √n, each fixed coefficient decays by at least
exp(-min(Re s, 1-Re s) · log n), up to the displayed constant.
A finite-head, uniform-tail argument treats even packet supports depending
on n.  This proves an eventual statement for each fixed conductor bound,
not a uniform estimate for conductors growing with n. -/

noncomputable section
namespace Yamamura.Research.WeilSplit

open Real Filter Topology MeasureTheory QuadraticCharacters NonsquareSmoothUpper CubicTest
  EffectiveGrhNonsquare GlobalReduction WeilNormalization WeilNonreal WeilPacket

variable {d : ℕ} [NeZero d]

def coeff (χ : DirichletCharacter ℂ d) (f : ℝ → ℝ) (s : Zero χ) : ℂ :=
  summand (DirichletCharacter.LFunction χ) (lift f) (zerosEquiv χ s)

def amplitude (χ : DirichletCharacter ℂ d) (s : Zero χ) : ℝ :=
  ‖coeff χ spline s‖

def gap (s : ℂ) : ℝ := 1/2 - |s.re - 1/2|

def weight (χ : DirichletCharacter ℂ d) (n : ℕ) (s : Zero χ) : ℝ :=
  amplitude χ s * exp (-gap s.val * log n)

lemma gap_pos (χ : DirichletCharacter ℂ d) (s : Zero χ) : 0 < gap s.val := by
  exact sub_pos.mpr (abs_lt.mpr ⟨by linarith [s.property.1], by linarith [s.property.2.1]⟩)

lemma amplitude_summable (χ : DirichletCharacter ℂ d) (hp : χ.IsPrimitive) :
    Summable (amplitude χ) := by
  suffices h : ∃ R, ComplexIdentity (DirichletCharacter.LFunction χ) R by
    obtain ⟨R,hi⟩ := h
    have hsum := (hi (lift spline) (Complex.ofRealCLM.contDiff.comp spline_C2)
      (spline_compact.comp_left Complex.ofReal_zero)).1
    have h' : Summable (coeff χ spline) := (zerosEquiv χ).summable_iff.mpr hsum
    exact h'.norm
  by_cases hd : d = 1
  · subst d
    refine ⟨zetaRhs,?_⟩
    rw [DirichletCharacter.LFunction_modOne_eq]
    exact zetaIdentity436port
  exact ⟨primitiveRhs χ, primitiveIdentity436port d χ (by have := NeZero.ne d; omega) hp⟩

lemma coeff_pair (χ : DirichletCharacter ℂ d) (t : ℝ) (s : Zero χ) :
    coeff χ (pair t) s = (Complex.exp ((s.val-1/2)*t) +
      Complex.exp (-((s.val-1/2)*t))) * coeff χ spline s := by
  unfold coeff summand
  rw [ft_zero_argument,ft_zero_argument,laplace_pair]
  exact mul_left_comm _ _ _

lemma coeff_pair_norm (χ : DirichletCharacter ℂ d) {t : ℝ} (ht : 0 ≤ t)
    (s : Zero χ) :
    ‖coeff χ (pair t) s‖ ≤ 2 * exp (|s.val.re - 1/2| * t) * amplitude χ s := by
  rw [coeff_pair, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply le_trans (norm_add_le _ _)
  rw [two_mul]
  apply add_le_add
  · rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.sub_re, Complex.div_ofNat_re, Complex.one_re]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) ht
  · rw [Complex.norm_exp, Complex.neg_re]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.sub_re, Complex.div_ofNat_re, Complex.one_re]
    rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right (neg_le_abs _) ht

lemma abs_term_le (χ : DirichletCharacter ℂ d) (f : ℝ → ℝ) (s : Zero χ) :
    |zeroTerm χ f s| ≤ ‖coeff χ f s‖ := by
  rw [← re_summand]
  exact Complex.abs_re_le_norm _

lemma defect_le (χ : DirichletCharacter ℂ d) {ε : ℝ} (hε : |ε| ≤ 1)
    {n : ℕ} (hn : 2 ≤ n) (s : Zero χ) :
    defect χ ε n s ≤ (4 * √(n:ℝ)) * weight χ n s := by
  have ht : 0 ≤ shift n := by linarith [shift_ge hn]
  let u := exp (|s.val.re - 1/2| * shift n)
  have h1 : ε * zeroTerm χ (pair (shift n)) s ≤ 2 * u * amplitude χ s := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hε).trans
      ((abs_term_le _ _ _).trans (coeff_pair_norm χ ht s))
  have h2 : -zeroTerm χ spline s ≤ u * amplitude χ s := by
    apply le_trans ((neg_le_abs _).trans (abs_term_le χ spline s))
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp_iff.mpr
      (mul_nonneg (abs_nonneg _) ht))
  have he : u ≤ √(n:ℝ) * exp (-gap s.val * log n) := by
    have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [show √(n:ℝ) = exp (log n / 2) by rw [Real.exp_half,Real.exp_log hp], ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ |s.val.re - 1/2| * log n :=
        mul_le_mul_of_nonneg_left (by unfold shift; linarith) (abs_nonneg _)
      _ = _ := by unfold gap; ring
  calc
    _ ≤ 4 * u * amplitude χ s := by unfold defect; linarith only [h1,h2]
    _ ≤ 4 * (√(n:ℝ) * exp (-gap s.val * log n)) * amplitude χ s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) (norm_nonneg _)
    _ = _ := by unfold weight; ring

lemma weight_nonneg (χ : DirichletCharacter ℂ d) (n : ℕ) (s : Zero χ) :
    0 ≤ weight χ n s := mul_nonneg (norm_nonneg _) (exp_pos _).le

lemma weight_le (χ : DirichletCharacter ℂ d) {n : ℕ} (hn : 1 ≤ n) (s : Zero χ) :
    weight χ n s ≤ amplitude χ s := by
  have hlog : 0 ≤ log n := Real.log_nonneg (by exact_mod_cast hn)
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (gap_pos χ s).le) hlog))

lemma weight_tendsto (χ : DirichletCharacter ℂ d) (s : Zero χ) :
    Tendsto (fun n : ℕ => weight χ n s) atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht := hl.const_mul_atTop_of_neg (neg_lt_zero.mpr (gap_pos χ s))
  simpa only [Function.comp_def,mul_zero,weight] using
    (Real.tendsto_exp_atBot.comp ht).const_mul (amplitude χ s)

/-- The support may change with n; no assumption on the location of
nontrivial zeros within the open strip is needed. -/
theorem uniform_small (χ : DirichletCharacter ℂ d) (hp : χ.IsPrimitive)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset (Zero χ), (∑ s ∈ S, weight χ n s) < δ := by
  classical
  obtain ⟨A,hA⟩ := summable_iff_vanishing_norm.mp (amplitude_summable χ hp)
    (δ/2) (by positivity)
  have hs : Tendsto (fun n => ∑ s ∈ A, weight χ n s) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum A (fun s _ => weight_tendsto χ s))
  filter_upwards [hs.eventually_lt_const (show 0 < δ/2 by positivity),
    eventually_ge_atTop 1] with n hn hn1
  intro S
  have hi : ∑ s ∈ S ∩ A, weight χ n s ≤ ∑ s ∈ A, weight χ n s :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_right ..)
      (fun s _ _ => weight_nonneg χ n s)
  have hd : Disjoint (S \ A) A :=
    Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_sdiff.mp h).2 h'
  have htail := hA (S \ A) hd
  rw [Real.norm_eq_abs] at htail
  have ht : ∑ s ∈ S \ A, weight χ n s ≤ ∑ s ∈ S \ A, amplitude χ s :=
    Finset.sum_le_sum fun s _ => weight_le χ hn1 s
  rw [← Finset.sum_inter_add_sum_sdiff S A]
  linarith only [hi,hn,ht,(abs_lt.mp htail).2]

theorem packet_weight (χ : DirichletCharacter ℂ d) {ε : ℝ} (hε : |ε| ≤ 1)
    {n : ℕ} (hn : 2 ≤ n) (h : Packet χ ε n) :
    ∃ S : Finset (Zero χ),
      (∀ s ∈ S, s.val.im ≠ 0 ∧ s.val.re ≠ 1/2 ∧ 0 < defect χ ε n s) ∧
      (3/1600 : ℝ) < ∑ s ∈ S, weight χ n s := by
  obtain ⟨S,hS,h⟩ := h
  refine ⟨S,hS,?_⟩
  have hx := h.trans_le (Finset.sum_le_sum fun s _ => defect_le χ hε hn s)
  rw [← Finset.mul_sum] at hx
  by_contra! h'
  have hle := mul_le_mul_of_nonneg_left h' (show 0 ≤ 4 * √(n:ℝ) by positivity)
  linarith only [hx,hle]

theorem eventually_no_packet (χ : DirichletCharacter ℂ d) (hp : χ.IsPrimitive)
    {ε : ℝ} (hε : |ε| ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ¬ Packet χ ε n := by
  filter_upwards [uniform_small χ hp (show (0:ℝ) < 3/1600 by norm_num),
    eventually_ge_atTop 2] with n hsmall hn
  intro h
  obtain ⟨S,_,hS⟩ := packet_weight χ hε hn h
  exact (not_lt_of_ge (hsmall S).le) hS

theorem eventually_no_zeta :
    ∀ᶠ n : ℕ in atTop, ¬ Packet (1 : DirichletCharacter ℂ 1) 1 n :=
  eventually_no_packet _ DirichletCharacter.isPrimitive_one_level_one (by norm_num)

theorem eventually_no_jacobi (d : ℕ) (hd : 1 < d) (hs : Squarefree d)
    (h4 : d % 4 = 1) :
    ∀ᶠ n : ℕ in atTop, ¬ JacobiPacket d n hd := by
  let _ : NeZero d := ⟨by omega⟩
  have ho : Odd d := Nat.odd_iff.mpr (by omega)
  exact eventually_no_packet (jacobiCharacter d hd)
    (jacobiCharacter_isPrimitive hd hs ho) (by norm_num)

/-- The quantifiers are for each bound, then eventually for every degree.
There is no dependence on the square part or the packet support. -/
theorem eventually_no_bounded (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ d ∈ Set.Iic B, ∀ hd : 1 < d,
      Squarefree d → d % 4 = 1 → ¬ JacobiPacket d n hd := by
  apply (Filter.eventually_all_finite (Set.finite_Iic B)).mpr
  intro d _
  by_cases H : 1 < d ∧ Squarefree d ∧ d % 4 = 1
  · filter_upwards [eventually_no_jacobi d H.1 H.2.1 H.2.2] with n h
    exact fun _ _ _ => h
  exact Eventually.of_forall fun _ hd hs h4 => False.elim (H ⟨hd,hs,h4⟩)

/-- Either this threshold is not yet reached, or a residual must come
from a Jacobi character with large conductor, not from zeta. -/
theorem residual_escape (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, NonsquareResidual n →
    ∃ (d t : ℕ) (hd : 1 < d), n = d * t^2 ∧ Squarefree d ∧ d % 4 = 1 ∧
      B < d ∧ JacobiPacket d n hd ∧ BadJacobi d hd := by
  filter_upwards [eventually_no_zeta, eventually_no_bounded B] with n hz hj
  intro hr
  obtain ⟨d,t,hd,hdt,hs,h4,h⟩ := residual_packet hr
  have hχ := h.resolve_left hz
  refine ⟨d,t,hd,hdt,hs,h4,lt_of_not_ge (fun hB => hj d hB hd hs h4 hχ),hχ,?_⟩
  let _ : NeZero d := ⟨by omega⟩
  have ho : Odd d := Nat.odd_iff.mpr (by omega)
  apply (not_rightFree_iff (jacobiCharacter d hd)).mp
  intro hf
  exact no_packet_of_rightFree _ (jacobiCharacter_isPrimitive hd hs ho)
    (jacobiCharacter_isQuadratic hd) (jacobiCharacter_even hd h4) hf (-1) n hχ

theorem counterexample_escape (B : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (∀ m : ℕ, OddSquare.Residual m → n ≠ m^2) →
      ¬ Nonempty ((truncatedLog n).Gal ≃* Equiv.Perm (Fin n)) →
      ∃ (d t : ℕ) (hd : 1 < d), n = d * t^2 ∧ Squarefree d ∧ d % 4 = 1 ∧
        B < d ∧ JacobiPacket d n hd ∧ BadJacobi d hd := by
  filter_upwards [residual_escape B, eventually_ge_atTop 1] with n h hn
  exact fun hex hf => h (counterexample_forces_nonreal hn hex hf).1

lemma squarefree_unique {n a b r t : ℕ} (hn : 0 < n) (ha : Squarefree a) (hb : Squarefree b)
    (hr : n = a * r^2) (ht : n = b * t^2) : a = b := by
  have har : a ≠ 0 ∧ r^2 ≠ 0 := mul_ne_zero_iff.mp (hr ▸ hn.ne')
  have hbt : b ≠ 0 ∧ t^2 ≠ 0 := mul_ne_zero_iff.mp (ht ▸ hn.ne')
  apply Nat.factorization_inj har.1 hbt.1
  ext p
  have he := congrArg (fun k : ℕ => k.factorization p) (hr.symm.trans ht)
  simp only [Nat.factorization_mul har.1 har.2,Nat.factorization_mul hbt.1 hbt.2,
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at he
  have ha' := (Nat.squarefree_iff_factorization_le_one har.1).mp ha p
  have hb' := (Nat.squarefree_iff_factorization_le_one hbt.1).mp hb p
  omega

/-- Unconditional Galois conclusion on all nonsquare degrees with bounded
squarefree kernel. No need to assume that the kernel is 1 mod 4. -/
theorem symmetric_bounded (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ d t : ℕ, 1 < d → d ≤ B → Squarefree d → n = d * t^2 →
      Nonempty ((truncatedLog n).Gal ≃* Equiv.Perm (Fin n)) := by
  filter_upwards [counterexample_escape B, eventually_ge_atTop 1] with n h hn
  intro d t hd hB hs ht
  have hex : ∀ m : ℕ, OddSquare.Residual m → n ≠ m^2 := by
    intro m _ hm
    exact hd.ne' (squarefree_unique hn hs squarefree_one ht (by simpa using hm : n = 1*m^2))
  by_contra hf
  obtain ⟨a,r,_,hr,ha,_,hgt,_⟩ := h hex hf
  have he := squarefree_unique hn hs ha ht hr
  omega

theorem symmetric_fixed (d : ℕ) (hd : 1 < d) (hs : Squarefree d) :
    ∀ᶠ t : ℕ in atTop, Nonempty ((truncatedLog (d*t^2)).Gal ≃* Equiv.Perm (Fin (d*t^2))) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (symmetric_bounded d)
  filter_upwards [eventually_ge_atTop N] with t ht
  have hsq : t ≤ t^2 := by nlinarith
  have hgt : N ≤ d*t^2 := ht.trans (hsq.trans (Nat.le_mul_of_pos_left _ (by omega)))
  exact hN _ hgt d t hd le_rfl hs rfl

end Yamamura.Research.WeilSplit
end
