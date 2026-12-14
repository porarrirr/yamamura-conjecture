import Yamamura.Research.WeilHeight

/-! # A signed, canonical finite zero test for large nonsquare degrees

All nonreal off-line zeros inside the indicated window are included, not
just a favorable subset. This is a necessity at a residual degree. Neither
the exclusion of the test uniformly for d ≤ n nor a new GRH is asserted. -/

noncomputable section
namespace Yamamura.Research.WeilSigned

open Real Filter Topology MeasureTheory QuadraticCharacters CubicTest
  EffectiveGrhNonsquare GlobalReduction WeilNormalization WeilNonreal WeilPacket WeilSplit WeilHeight


lemma ample_margin (x : ℝ) (hx : 100000000 ≤ x) :
    9 + (43/24)*log x + (3/400)*√x + (1/8)*√x < (5/36) * √x := by
  have hx0 : 0 < x := by linarith
  have hs : 10000 ≤ √x := (Real.le_sqrt (by norm_num) hx0.le).mpr (by linarith)
  have hh := log_le_sub_one_of_pos (show 0 < √x / 8192 by positivity)
  rw [log_div (by positivity) (by norm_num), Real.log_sqrt hx0.le,
    show (8192 : ℝ) = 2^13 by norm_num,Real.log_pow] at hh
  norm_num at hh
  linarith [Real.log_two_lt_d9]

/-- Under the arithmetic residual and for n sufficiently large for the fixed
ζ factor, the *signed* Jacobi sum exceeds √n/8. -/
theorem residual_total {d n t : ℕ} (hd : 1 < d) (hr : NonsquareResidual n)
    (hdt : n = d * t^2) (h4 : d % 4 = 1) (hn : 100000000 ≤ n)
    (hz : ¬ Packet (1 : DirichletCharacter ℂ 1) 1 n) :
    (1/8:ℝ) * √(n:ℝ) < (-1) * rhs (jacobiCharacter d hd) (pair (shift n)) -
      2 * rhs (jacobiCharacter d hd) spline := by
  have h2 : 2 ≤ n := by omega
  have h0 := signed_bound (1 : DirichletCharacter ℂ 1)
    DirichletCharacter.isPrimitive_one_level_one
    (fun x => Or.inr (Or.inl (one_val x))) DirichletCharacter.even_one 1 n (zeta_support n) hz
  have hπ : 0 ≤ log π := log_nonneg (by linarith [Real.pi_gt_three])
  have hdn : d ≤ n := Nat.le_of_dvd (by omega) (hdt ▸ dvd_mul_right d _)
  have hlog := log_le_log (show (0:ℝ) < d by exact_mod_cast (show 0 < d by omega))
    (show (d:ℝ) ≤ n by exact_mod_cast hdn)
  have hshift : (5/36:ℝ) * √(n:ℝ) ≤ 2 * (laplace (pair (shift n)) (1/2)).re :=
    shifted_pole_ge (by exact_mod_cast (show 0 < n by omega))
  have hcut := ample_margin (n:ℝ) (by exact_mod_cast hn)
  have hm := split_mass hr hdt h4
  simp only [rhs,ite_true,Nat.cast_one,log_one,centered_vanish,shift_zero h2,
    spline_zero,show d ≠ 1 by omega,ite_false] at h0 ⊢
  linarith only [hm,hcut,h0,hπ,hlog,hshift,archTerm_le,pole_bounds.2,primeSum_upper hd h2]

variable {d : ℕ} [NeZero d]

/-- This window is independent of the observed signs. -/
def window (R : ℝ) (n : ℕ) (z : ℂ) : Prop :=
  z.im ≠ 0 ∧ z.re ≠ 1/2 ∧ price n z < R

lemma window_finite (χ : DirichletCharacter ℂ d) (hd : 1 < d) (hp : χ.IsPrimitive)
    (R : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    {s : Zero χ | window R n s.val}.Finite := by
  have hf := (Zeta23.ThmE.LSeam_of hd hp).finite_window (-R) R
  refine (hf.preimage (f := fun s : Zero χ => s.val) Subtype.val_injective.injOn).subset ?_
  intro s hs
  have hs' : window R n s.val := hs
  have hlog : 0 ≤ log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hle : 1 + s.val.im^2 ≤ price n s.val := by
    exact le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp_iff.mpr (mul_nonneg (gap_pos χ s).le hlog))
  have hr : 1 + s.val.im^2 < R := hle.trans_lt hs'.2.2
  exact ⟨⟨s.property.2.2,s.property.1,s.property.2.1⟩,
    by nlinarith [sq_nonneg (s.val.im + 1/2)],by nlinarith [sq_nonneg (s.val.im - 1/2)]⟩

lemma outside_bound (χ : DirichletCharacter ℂ d) {R : ℝ} (hR : 0 < R)
    {n : ℕ} (hn : 2 ≤ n) (s : Zero χ) (ho : ¬ window R n s.val) :
    R * defect χ (-1) n s ≤ (4 * √(n:ℝ)) * cost χ s := by
  by_cases h : 0 < defect χ (-1) n s
  · obtain ⟨hi,hg⟩ := jacobi_support χ n s h
    have hr : R ≤ price n s.val := le_of_not_gt fun ht => ho ⟨hi,hg,ht⟩
    calc
      _ ≤ price n s.val * defect χ (-1) n s := mul_le_mul_of_nonneg_right hr h.le
      _ ≤ price n s.val * ((4 * √(n:ℝ)) * weight χ n s) :=
        mul_le_mul_of_nonneg_left (defect_le χ (by norm_num) hn s) (hR.le.trans hr)
      _ = _ := by rw [mul_left_comm, price_weight]
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos hR.le (not_lt.mp h))
    (by unfold cost amplitude; positivity)

lemma outside_sum (χ : DirichletCharacter ℂ d) {C : ℝ} (hC : 0 < C)
    (hb : ∀ S : Finset (Zero χ), ∑ s ∈ S, cost χ s ≤ C) {n : ℕ} (hn : 2 ≤ n)
    (S : Finset (Zero χ)) (ho : ∀ s ∈ S, ¬ window (64*C) n s.val) :
    ∑ s ∈ S, defect χ (-1) n s ≤ (1/16 : ℝ) * √(n:ℝ) := by
  apply le_of_mul_le_mul_left _ (show 0 < 64*C by positivity)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ s ∈ S, (4 * √(n:ℝ)) * cost χ s :=
      Finset.sum_le_sum fun s hs => outside_bound χ (by positivity) hn s (ho s hs)
    _ = (4 * √(n:ℝ)) * ∑ s ∈ S, cost χ s := by rw [Finset.mul_sum]
    _ ≤ (4 * √(n:ℝ)) * C := mul_le_mul_of_nonneg_left (hb S) (by positivity)
    _ = _ := by ring

theorem signed_window (χ : DirichletCharacter ℂ d) (hd : 1 < d) (hp : χ.IsPrimitive)
    (hq : χ.IsQuadratic) (he : χ.Even) {C : ℝ} (hC : 0 < C)
    (hb : ∀ S : Finset (Zero χ), ∑ s ∈ S, cost χ s ≤ C) {n : ℕ} (hn : 2 ≤ n)
    (h : (1/8:ℝ) * √(n:ℝ) < (-1) * rhs χ (pair (shift n)) - 2 * rhs χ spline) :
    ∃ S : Finset (Zero χ), (∀ s, s ∈ S ↔ window (64*C) n s.val) ∧
      (1/16:ℝ) * √(n:ℝ) < ∑ s ∈ S, defect χ (-1) n s := by
  classical
  have hw := compactWeil436port d χ hp hq he
  have hsum : HasSum (defect χ (-1) n)
      ((-1) * rhs χ (pair (shift n)) - 2 * rhs χ spline) :=
    ((hw (pair (shift n)) (pair_C2 _) (pair_compact _) (pair_even _)).mul_left (-1)).sub
      ((hw spline spline_C2 spline_compact spline_neg).mul_left 2)
  let S := (window_finite χ hd hp (64*C) hn).toFinset
  have hS (s : Zero χ) : s ∈ S ↔ window (64*C) n s.val := Set.Finite.mem_toFinset _
  refine ⟨S,hS,?_⟩
  obtain ⟨T,hT,hlarge⟩ := ((eventually_ge_atTop S).and
    (Tendsto.eventually_const_lt h hsum)).exists
  have hsmall : ∑ s ∈ T \ S, defect χ (-1) n s ≤ (1/16:ℝ) * √(n:ℝ) := by
    apply outside_sum χ hC hb hn
    intro s hs hg
    exact (Finset.mem_sdiff.mp hs).2 ((hS s).mpr hg)
  change (1/8:ℝ) * √(n:ℝ) < ∑ s ∈ T, defect χ (-1) n s at hlarge
  rw [← Finset.sum_sdiff hT] at hlarge
  linarith only [hsmall,hlarge]

def SignedJacobi (C : ℝ) (d n : ℕ) (hd : 1 < d) : Prop :=
  let _ : NeZero d := ⟨by omega⟩
  ∃ S : Finset (Zero (jacobiCharacter d hd)),
    (∀ s, s ∈ S ↔ window (C*(1+log d)) n s.val) ∧
    (1/16:ℝ) * √(n:ℝ) < ∑ s ∈ S, defect (jacobiCharacter d hd) (-1) n s

theorem counterexample_signed :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, ∀ᶠ n : ℕ in atTop,
      (∀ m : ℕ, OddSquare.Residual m → n ≠ m^2) →
      ¬ Nonempty ((truncatedLog n).Gal ≃* Equiv.Perm (Fin n)) →
      ∃ (d t : ℕ) (hd : 1 < d), n = d * t^2 ∧ Squarefree d ∧ d % 4 = 1 ∧
        B < d ∧ SignedJacobi C d n hd := by
  obtain ⟨C,hC,hc⟩ := uniform_moment
  refine ⟨64*C,by positivity,?_⟩
  intro B
  filter_upwards [residual_escape B,eventually_no_zeta,eventually_ge_atTop 100000000]
    with n h hz hn
  intro hex hf
  have hr := (counterexample_forces_nonreal (by omega) hex hf).1
  obtain ⟨d,t,hd,hdt,hs,h4,hB,_⟩ := h hr
  let _ : NeZero d := ⟨by omega⟩
  have hp := jacobiCharacter_isPrimitive hd hs (Nat.odd_iff.mpr (by omega))
  have hlog : 0 ≤ log d := Real.log_nonneg (by exact_mod_cast hd.le)
  have htot := residual_total hd hr hdt h4 hn hz
  have hw := signed_window (jacobiCharacter d hd) hd hp
    (jacobiCharacter_isQuadratic hd) (jacobiCharacter_even hd h4)
    (show 0 < C*(1 + log d) by positivity) (hc d _ hd hp) (by omega) htot
  refine ⟨d,t,hd,hdt,hs,h4,hB,?_⟩
  rw [← mul_assoc 64 C] at hw
  exact hw

end Yamamura.Research.WeilSigned
end
